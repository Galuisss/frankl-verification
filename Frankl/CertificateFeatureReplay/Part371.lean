import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part371
import Frankl.CertificateFeatureReplay.Part369
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11872_0_0j0 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t0
private theorem n11872_0_0j1 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t1
private theorem n11872_0_0j2 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t2
private theorem n11872_0_0j3 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t3
private theorem n11872_0_0j5 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t5
private theorem n11872_0_0j6 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11872_0_0v (fun _ => activeSpan140) n11872_0_0t6
private theorem n11872_0_0j7 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t7
private theorem n11872_0_0j8 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t8
private theorem n11872_0_0j9 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11872_0_0v (by simp) n11872_0_0t9
private theorem n11872_0_0j4 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11872_valid endpointValue11873_valid endpointPass11872_4
private theorem n11872_0_0j10 : SpanFeatureComponent (atomOwner ⟨11872,by decide⟩) 140 (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11872_valid endpointValue11873_valid endpointPass11872_10
theorem atomReplay11872 : Numerics.SpanFeatureBounds (atomOwner ⟨11872,by decide⟩) (atomSpan ⟨11872,by decide⟩) (atomLeft ⟨11872,by decide⟩) (atomRight ⟨11872,by decide⟩) := by
  have hs : atomSpan ⟨11872,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11872,by decide⟩ = (⟨3972471697,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11872,by decide⟩ = (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11872_0_0j0
  · exact n11872_0_0j1
  · exact n11872_0_0j2
  · exact n11872_0_0j3
  · exact n11872_0_0j4
  · exact n11872_0_0j5
  · exact n11872_0_0j6
  · exact n11872_0_0j7
  · exact n11872_0_0j8
  · exact n11872_0_0j9
  · exact n11872_0_0j10
private theorem n11873_0_0j0 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t0
private theorem n11873_0_0j1 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t1
private theorem n11873_0_0j2 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t2
private theorem n11873_0_0j3 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t3
private theorem n11873_0_0j5 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t5
private theorem n11873_0_0j6 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11873_0_0v (fun _ => activeSpan140) n11873_0_0t6
private theorem n11873_0_0j7 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t7
private theorem n11873_0_0j8 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t8
private theorem n11873_0_0j9 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11873_0_0v (by simp) n11873_0_0t9
private theorem n11873_0_0j4 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11873_valid endpointValue11874_valid endpointPass11873_4
private theorem n11873_0_0j10 : SpanFeatureComponent (atomOwner ⟨11873,by decide⟩) 140 (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) (⟨35921,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11873_valid endpointValue11874_valid endpointPass11873_10
theorem atomReplay11873 : Numerics.SpanFeatureBounds (atomOwner ⟨11873,by decide⟩) (atomSpan ⟨11873,by decide⟩) (atomLeft ⟨11873,by decide⟩) (atomRight ⟨11873,by decide⟩) := by
  have hs : atomSpan ⟨11873,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11873,by decide⟩ = (⟨1271207497,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11873,by decide⟩ = (⟨35921,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11873_0_0j0
  · exact n11873_0_0j1
  · exact n11873_0_0j2
  · exact n11873_0_0j3
  · exact n11873_0_0j4
  · exact n11873_0_0j5
  · exact n11873_0_0j6
  · exact n11873_0_0j7
  · exact n11873_0_0j8
  · exact n11873_0_0j9
  · exact n11873_0_0j10
private theorem n11874_0_0j0 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t0
private theorem n11874_0_0j1 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t1
private theorem n11874_0_0j2 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t2
private theorem n11874_0_0j3 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t3
private theorem n11874_0_0j5 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t5
private theorem n11874_0_0j6 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11874_0_0v (fun _ => activeSpan140) n11874_0_0t6
private theorem n11874_0_0j7 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t7
private theorem n11874_0_0j8 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t8
private theorem n11874_0_0j9 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11874_0_0v (by simp) n11874_0_0t9
private theorem n11874_0_0j4 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11874_valid endpointValue11875_valid endpointPass11874_4
private theorem n11874_0_0j10 : SpanFeatureComponent (atomOwner ⟨11874,by decide⟩) 140 (⟨35921,51200,by decide,by decide⟩ : ℚ) (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11874_valid endpointValue11875_valid endpointPass11874_10
theorem atomReplay11874 : Numerics.SpanFeatureBounds (atomOwner ⟨11874,by decide⟩) (atomSpan ⟨11874,by decide⟩) (atomLeft ⟨11874,by decide⟩) (atomRight ⟨11874,by decide⟩) := by
  have hs : atomSpan ⟨11874,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11874,by decide⟩ = (⟨35921,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11874,by decide⟩ = (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11874_0_0j0
  · exact n11874_0_0j1
  · exact n11874_0_0j2
  · exact n11874_0_0j3
  · exact n11874_0_0j4
  · exact n11874_0_0j5
  · exact n11874_0_0j6
  · exact n11874_0_0j7
  · exact n11874_0_0j8
  · exact n11874_0_0j9
  · exact n11874_0_0j10
private theorem n11875_0_0j0 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t0
private theorem n11875_0_0j1 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t1
private theorem n11875_0_0j2 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t2
private theorem n11875_0_0j3 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t3
private theorem n11875_0_0j5 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t5
private theorem n11875_0_0j6 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11875_0_0v (fun _ => activeSpan140) n11875_0_0t6
private theorem n11875_0_0j7 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t7
private theorem n11875_0_0j8 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t8
private theorem n11875_0_0j9 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11875_0_0v (by simp) n11875_0_0t9
private theorem n11875_0_0j4 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11875_valid endpointValue11876_valid endpointPass11875_4
private theorem n11875_0_0j10 : SpanFeatureComponent (atomOwner ⟨11875,by decide⟩) 140 (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11875_valid endpointValue11876_valid endpointPass11875_10
theorem atomReplay11875 : Numerics.SpanFeatureBounds (atomOwner ⟨11875,by decide⟩) (atomSpan ⟨11875,by decide⟩) (atomLeft ⟨11875,by decide⟩) (atomRight ⟨11875,by decide⟩) := by
  have hs : atomSpan ⟨11875,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11875,by decide⟩ = (⟨31781016863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11875,by decide⟩ = (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11875_0_0j0
  · exact n11875_0_0j1
  · exact n11875_0_0j2
  · exact n11875_0_0j3
  · exact n11875_0_0j4
  · exact n11875_0_0j5
  · exact n11875_0_0j6
  · exact n11875_0_0j7
  · exact n11875_0_0j8
  · exact n11875_0_0j9
  · exact n11875_0_0j10
private theorem n11876_0_0j0 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t0
private theorem n11876_0_0j1 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t1
private theorem n11876_0_0j2 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t2
private theorem n11876_0_0j3 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t3
private theorem n11876_0_0j5 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t5
private theorem n11876_0_0j6 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11876_0_0v (fun _ => activeSpan140) n11876_0_0t6
private theorem n11876_0_0j7 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t7
private theorem n11876_0_0j8 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t8
private theorem n11876_0_0j9 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11876_0_0v (by simp) n11876_0_0t9
private theorem n11876_0_0j4 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11876_valid endpointValue11877_valid endpointPass11876_4
private theorem n11876_0_0j10 : SpanFeatureComponent (atomOwner ⟨11876,by decide⟩) 140 (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11876_valid endpointValue11877_valid endpointPass11876_10
theorem atomReplay11876 : Numerics.SpanFeatureBounds (atomOwner ⟨11876,by decide⟩) (atomSpan ⟨11876,by decide⟩) (atomLeft ⟨11876,by decide⟩) (atomRight ⟨11876,by decide⟩) := by
  have hs : atomSpan ⟨11876,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11876,by decide⟩ = (⟨794535811,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11876,by decide⟩ = (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11876_0_0j0
  · exact n11876_0_0j1
  · exact n11876_0_0j2
  · exact n11876_0_0j3
  · exact n11876_0_0j4
  · exact n11876_0_0j5
  · exact n11876_0_0j6
  · exact n11876_0_0j7
  · exact n11876_0_0j8
  · exact n11876_0_0j9
  · exact n11876_0_0j10
private theorem n11877_0_0j0 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t0
private theorem n11877_0_0j1 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t1
private theorem n11877_0_0j2 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t2
private theorem n11877_0_0j3 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t3
private theorem n11877_0_0j5 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t5
private theorem n11877_0_0j6 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11877_0_0v (fun _ => activeSpan140) n11877_0_0t6
private theorem n11877_0_0j7 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t7
private theorem n11877_0_0j8 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t8
private theorem n11877_0_0j9 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11877_0_0v (by simp) n11877_0_0t9
private theorem n11877_0_0j4 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11877_valid endpointValue11878_valid endpointPass11877_4
private theorem n11877_0_0j10 : SpanFeatureComponent (atomOwner ⟨11877,by decide⟩) 140 (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) (⟨99319579,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11877_valid endpointValue11878_valid endpointPass11877_10
theorem atomReplay11877 : Numerics.SpanFeatureBounds (atomOwner ⟨11877,by decide⟩) (atomSpan ⟨11877,by decide⟩) (atomLeft ⟨11877,by decide⟩) (atomRight ⟨11877,by decide⟩) := by
  have hs : atomSpan ⟨11877,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11877,by decide⟩ = (⟨1177105503,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11877,by decide⟩ = (⟨99319579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11877_0_0j0
  · exact n11877_0_0j1
  · exact n11877_0_0j2
  · exact n11877_0_0j3
  · exact n11877_0_0j4
  · exact n11877_0_0j5
  · exact n11877_0_0j6
  · exact n11877_0_0j7
  · exact n11877_0_0j8
  · exact n11877_0_0j9
  · exact n11877_0_0j10
private theorem n11878_0_0j0 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t0
private theorem n11878_0_0j1 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t1
private theorem n11878_0_0j2 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t2
private theorem n11878_0_0j3 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t3
private theorem n11878_0_0j5 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t5
private theorem n11878_0_0j6 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11878_0_0v (fun _ => activeSpan140) n11878_0_0t6
private theorem n11878_0_0j7 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t7
private theorem n11878_0_0j8 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t8
private theorem n11878_0_0j9 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11878_0_0v (by simp) n11878_0_0t9
private theorem n11878_0_0j4 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11878_valid endpointValue11879_valid endpointPass11878_4
private theorem n11878_0_0j10 : SpanFeatureComponent (atomOwner ⟨11878,by decide⟩) 140 (⟨99319579,141557760,by decide,by decide⟩ : ℚ) (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11878_valid endpointValue11879_valid endpointPass11878_10
theorem atomReplay11878 : Numerics.SpanFeatureBounds (atomOwner ⟨11878,by decide⟩) (atomSpan ⟨11878,by decide⟩) (atomLeft ⟨11878,by decide⟩) (atomRight ⟨11878,by decide⟩) := by
  have hs : atomSpan ⟨11878,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11878,by decide⟩ = (⟨99319579,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11878,by decide⟩ = (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11878_0_0j0
  · exact n11878_0_0j1
  · exact n11878_0_0j2
  · exact n11878_0_0j3
  · exact n11878_0_0j4
  · exact n11878_0_0j5
  · exact n11878_0_0j6
  · exact n11878_0_0j7
  · exact n11878_0_0j8
  · exact n11878_0_0j9
  · exact n11878_0_0j10
private theorem n11879_0_0j0 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t0
private theorem n11879_0_0j1 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t1
private theorem n11879_0_0j2 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t2
private theorem n11879_0_0j3 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t3
private theorem n11879_0_0j5 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t5
private theorem n11879_0_0j6 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11879_0_0v (fun _ => activeSpan140) n11879_0_0t6
private theorem n11879_0_0j7 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t7
private theorem n11879_0_0j8 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t8
private theorem n11879_0_0j9 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11879_0_0v (by simp) n11879_0_0t9
private theorem n11879_0_0j4 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11879_valid endpointValue11880_valid endpointPass11879_4
private theorem n11879_0_0j10 : SpanFeatureComponent (atomOwner ⟨11879,by decide⟩) 140 (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) (⟨147143983,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11879_valid endpointValue11880_valid endpointPass11879_10
theorem atomReplay11879 : Numerics.SpanFeatureBounds (atomOwner ⟨11879,by decide⟩) (atomSpan ⟨11879,by decide⟩) (atomLeft ⟨11879,by decide⟩) (atomRight ⟨11879,by decide⟩) := by
  have hs : atomSpan ⟨11879,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11879,by decide⟩ = (⟨31782682531,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11879,by decide⟩ = (⟨147143983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11879_0_0j0
  · exact n11879_0_0j1
  · exact n11879_0_0j2
  · exact n11879_0_0j3
  · exact n11879_0_0j4
  · exact n11879_0_0j5
  · exact n11879_0_0j6
  · exact n11879_0_0j7
  · exact n11879_0_0j8
  · exact n11879_0_0j9
  · exact n11879_0_0j10
private theorem n11880_0_0j0 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t0
private theorem n11880_0_0j1 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t1
private theorem n11880_0_0j2 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t2
private theorem n11880_0_0j3 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t3
private theorem n11880_0_0j5 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t5
private theorem n11880_0_0j6 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11880_0_0v (fun _ => activeSpan140) n11880_0_0t6
private theorem n11880_0_0j7 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t7
private theorem n11880_0_0j8 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t8
private theorem n11880_0_0j9 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11880_0_0v (by simp) n11880_0_0t9
private theorem n11880_0_0j4 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11880_valid endpointValue11881_valid endpointPass11880_4
private theorem n11880_0_0j10 : SpanFeatureComponent (atomOwner ⟨11880,by decide⟩) 140 (⟨147143983,209715200,by decide,by decide⟩ : ℚ) (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11880_valid endpointValue11881_valid endpointPass11880_10
theorem atomReplay11880 : Numerics.SpanFeatureBounds (atomOwner ⟨11880,by decide⟩) (atomSpan ⟨11880,by decide⟩) (atomLeft ⟨11880,by decide⟩) (atomRight ⟨11880,by decide⟩) := by
  have hs : atomSpan ⟨11880,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11880,by decide⟩ = (⟨147143983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11880,by decide⟩ = (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11880_0_0j0
  · exact n11880_0_0j1
  · exact n11880_0_0j2
  · exact n11880_0_0j3
  · exact n11880_0_0j4
  · exact n11880_0_0j5
  · exact n11880_0_0j6
  · exact n11880_0_0j7
  · exact n11880_0_0j8
  · exact n11880_0_0j9
  · exact n11880_0_0j10
private theorem n11881_0_0j0 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t0
private theorem n11881_0_0j1 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t1
private theorem n11881_0_0j2 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t2
private theorem n11881_0_0j3 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t3
private theorem n11881_0_0j5 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t5
private theorem n11881_0_0j6 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11881_0_0v (fun _ => activeSpan140) n11881_0_0t6
private theorem n11881_0_0j7 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t7
private theorem n11881_0_0j8 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t8
private theorem n11881_0_0j9 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11881_0_0v (by simp) n11881_0_0t9
private theorem n11881_0_0j4 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11881_valid endpointValue11882_valid endpointPass11881_4
private theorem n11881_0_0j10 : SpanFeatureComponent (atomOwner ⟨11881,by decide⟩) 140 (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) (⟨62078003,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11881_valid endpointValue11882_valid endpointPass11881_10
theorem atomReplay11881 : Numerics.SpanFeatureBounds (atomOwner ⟨11881,by decide⟩) (atomSpan ⟨11881,by decide⟩) (atomLeft ⟨11881,by decide⟩) (atomRight ⟨11881,by decide⟩) := by
  have hs : atomSpan ⟨11881,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11881,by decide⟩ = (⟨6356703733,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11881,by decide⟩ = (⟨62078003,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11881_0_0j0
  · exact n11881_0_0j1
  · exact n11881_0_0j2
  · exact n11881_0_0j3
  · exact n11881_0_0j4
  · exact n11881_0_0j5
  · exact n11881_0_0j6
  · exact n11881_0_0j7
  · exact n11881_0_0j8
  · exact n11881_0_0j9
  · exact n11881_0_0j10
private theorem n11882_0_0j0 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t0
private theorem n11882_0_0j1 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t1
private theorem n11882_0_0j2 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t2
private theorem n11882_0_0j3 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t3
private theorem n11882_0_0j5 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t5
private theorem n11882_0_0j6 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11882_0_0v (fun _ => activeSpan140) n11882_0_0t6
private theorem n11882_0_0j7 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t7
private theorem n11882_0_0j8 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t8
private theorem n11882_0_0j9 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11882_0_0v (by simp) n11882_0_0t9
private theorem n11882_0_0j4 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11882_valid endpointValue11883_valid endpointPass11882_4
private theorem n11882_0_0j10 : SpanFeatureComponent (atomOwner ⟨11882,by decide⟩) 140 (⟨62078003,88473600,by decide,by decide⟩ : ℚ) (⟨235439681,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11882_valid endpointValue11883_valid endpointPass11882_10
theorem atomReplay11882 : Numerics.SpanFeatureBounds (atomOwner ⟨11882,by decide⟩) (atomSpan ⟨11882,by decide⟩) (atomLeft ⟨11882,by decide⟩) (atomRight ⟨11882,by decide⟩) := by
  have hs : atomSpan ⟨11882,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11882,by decide⟩ = (⟨62078003,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11882,by decide⟩ = (⟨235439681,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11882_0_0j0
  · exact n11882_0_0j1
  · exact n11882_0_0j2
  · exact n11882_0_0j3
  · exact n11882_0_0j4
  · exact n11882_0_0j5
  · exact n11882_0_0j6
  · exact n11882_0_0j7
  · exact n11882_0_0j8
  · exact n11882_0_0j9
  · exact n11882_0_0j10
private theorem n11883_0_0j0 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t0
private theorem n11883_0_0j1 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t1
private theorem n11883_0_0j2 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t2
private theorem n11883_0_0j3 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t3
private theorem n11883_0_0j5 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t5
private theorem n11883_0_0j6 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11883_0_0v (fun _ => activeSpan140) n11883_0_0t6
private theorem n11883_0_0j7 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t7
private theorem n11883_0_0j8 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t8
private theorem n11883_0_0j9 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11883_0_0v (by simp) n11883_0_0t9
private theorem n11883_0_0j4 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11883_valid endpointValue11884_valid endpointPass11883_4
private theorem n11883_0_0j10 : SpanFeatureComponent (atomOwner ⟨11883,by decide⟩) 140 (⟨235439681,335544320,by decide,by decide⟩ : ℚ) (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11883_valid endpointValue11884_valid endpointPass11883_10
theorem atomReplay11883 : Numerics.SpanFeatureBounds (atomOwner ⟨11883,by decide⟩) (atomSpan ⟨11883,by decide⟩) (atomLeft ⟨11883,by decide⟩) (atomRight ⟨11883,by decide⟩) := by
  have hs : atomSpan ⟨11883,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11883,by decide⟩ = (⟨235439681,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11883,by decide⟩ = (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11883_0_0j0
  · exact n11883_0_0j1
  · exact n11883_0_0j2
  · exact n11883_0_0j3
  · exact n11883_0_0j4
  · exact n11883_0_0j5
  · exact n11883_0_0j6
  · exact n11883_0_0j7
  · exact n11883_0_0j8
  · exact n11883_0_0j9
  · exact n11883_0_0j10
private theorem n11884_0_0j0 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t0
private theorem n11884_0_0j1 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t1
private theorem n11884_0_0j2 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t2
private theorem n11884_0_0j3 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t3
private theorem n11884_0_0j5 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t5
private theorem n11884_0_0j6 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11884_0_0v (fun _ => activeSpan140) n11884_0_0t6
private theorem n11884_0_0j7 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t7
private theorem n11884_0_0j8 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t8
private theorem n11884_0_0j9 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11884_0_0v (by simp) n11884_0_0t9
private theorem n11884_0_0j4 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11884_valid endpointValue11885_valid endpointPass11884_4
private theorem n11884_0_0j10 : SpanFeatureComponent (atomOwner ⟨11884,by decide⟩) 140 (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11884_valid endpointValue11885_valid endpointPass11884_10
theorem atomReplay11884 : Numerics.SpanFeatureBounds (atomOwner ⟨11884,by decide⟩) (atomSpan ⟨11884,by decide⟩) (atomLeft ⟨11884,by decide⟩) (atomRight ⟨11884,by decide⟩) := by
  have hs : atomSpan ⟨11884,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11884,by decide⟩ = (⟨3973097107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11884,by decide⟩ = (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11884_0_0j0
  · exact n11884_0_0j1
  · exact n11884_0_0j2
  · exact n11884_0_0j3
  · exact n11884_0_0j4
  · exact n11884_0_0j5
  · exact n11884_0_0j6
  · exact n11884_0_0j7
  · exact n11884_0_0j8
  · exact n11884_0_0j9
  · exact n11884_0_0j10
private theorem n11885_0_0j0 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t0
private theorem n11885_0_0j1 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t1
private theorem n11885_0_0j2 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t2
private theorem n11885_0_0j3 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t3
private theorem n11885_0_0j5 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t5
private theorem n11885_0_0j6 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11885_0_0v (fun _ => activeSpan140) n11885_0_0t6
private theorem n11885_0_0j7 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t7
private theorem n11885_0_0j8 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t8
private theorem n11885_0_0j9 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11885_0_0v (by simp) n11885_0_0t9
private theorem n11885_0_0j4 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11885_valid endpointValue11886_valid endpointPass11885_4
private theorem n11885_0_0j10 : SpanFeatureComponent (atomOwner ⟨11885,by decide⟩) 140 (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) (⟨3678891,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11885_valid endpointValue11886_valid endpointPass11885_10
theorem atomReplay11885 : Numerics.SpanFeatureBounds (atomOwner ⟨11885,by decide⟩) (atomSpan ⟨11885,by decide⟩) (atomLeft ⟨11885,by decide⟩) (atomRight ⟨11885,by decide⟩) := by
  have hs : atomSpan ⟨11885,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11885,by decide⟩ = (⟨31785197293,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11885,by decide⟩ = (⟨3678891,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11885_0_0j0
  · exact n11885_0_0j1
  · exact n11885_0_0j2
  · exact n11885_0_0j3
  · exact n11885_0_0j4
  · exact n11885_0_0j5
  · exact n11885_0_0j6
  · exact n11885_0_0j7
  · exact n11885_0_0j8
  · exact n11885_0_0j9
  · exact n11885_0_0j10
private theorem n11886_0_0j0 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t0
private theorem n11886_0_0j1 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t1
private theorem n11886_0_0j2 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t2
private theorem n11886_0_0j3 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t3
private theorem n11886_0_0j5 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t5
private theorem n11886_0_0j6 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11886_0_0v (fun _ => activeSpan140) n11886_0_0t6
private theorem n11886_0_0j7 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t7
private theorem n11886_0_0j8 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t8
private theorem n11886_0_0j9 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11886_0_0v (by simp) n11886_0_0t9
private theorem n11886_0_0j4 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11886_valid endpointValue11887_valid endpointPass11886_4
private theorem n11886_0_0j10 : SpanFeatureComponent (atomOwner ⟨11886,by decide⟩) 140 (⟨3678891,5242880,by decide,by decide⟩ : ℚ) (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11886_valid endpointValue11887_valid endpointPass11886_10
theorem atomReplay11886 : Numerics.SpanFeatureBounds (atomOwner ⟨11886,by decide⟩) (atomSpan ⟨11886,by decide⟩) (atomLeft ⟨11886,by decide⟩) (atomRight ⟨11886,by decide⟩) := by
  have hs : atomSpan ⟨11886,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11886,by decide⟩ = (⟨3678891,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11886,by decide⟩ = (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11886_0_0j0
  · exact n11886_0_0j1
  · exact n11886_0_0j2
  · exact n11886_0_0j3
  · exact n11886_0_0j4
  · exact n11886_0_0j5
  · exact n11886_0_0j6
  · exact n11886_0_0j7
  · exact n11886_0_0j8
  · exact n11886_0_0j9
  · exact n11886_0_0j10
private theorem n11887_0_0j0 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t0
private theorem n11887_0_0j1 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t1
private theorem n11887_0_0j2 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t2
private theorem n11887_0_0j3 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t3
private theorem n11887_0_0j5 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t5
private theorem n11887_0_0j6 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11887_0_0v (fun _ => activeSpan140) n11887_0_0t6
private theorem n11887_0_0j7 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t7
private theorem n11887_0_0j8 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t8
private theorem n11887_0_0j9 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11887_0_0v (by simp) n11887_0_0t9
private theorem n11887_0_0j4 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11887_valid endpointValue11888_valid endpointPass11887_4
private theorem n11887_0_0j10 : SpanFeatureComponent (atomOwner ⟨11887,by decide⟩) 140 (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11887_valid endpointValue11888_valid endpointPass11887_10
theorem atomReplay11887 : Numerics.SpanFeatureBounds (atomOwner ⟨11887,by decide⟩) (atomSpan ⟨11887,by decide⟩) (atomLeft ⟨11887,by decide⟩) (atomRight ⟨11887,by decide⟩) := by
  have hs : atomSpan ⟨11887,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11887,by decide⟩ = (⟨31786039691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11887,by decide⟩ = (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11887_0_0j0
  · exact n11887_0_0j1
  · exact n11887_0_0j2
  · exact n11887_0_0j3
  · exact n11887_0_0j4
  · exact n11887_0_0j5
  · exact n11887_0_0j6
  · exact n11887_0_0j7
  · exact n11887_0_0j8
  · exact n11887_0_0j9
  · exact n11887_0_0j10
private theorem n11888_0_0j0 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t0
private theorem n11888_0_0j1 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t1
private theorem n11888_0_0j2 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t2
private theorem n11888_0_0j3 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t3
private theorem n11888_0_0j5 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t5
private theorem n11888_0_0j6 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11888_0_0v (fun _ => activeSpan140) n11888_0_0t6
private theorem n11888_0_0j7 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t7
private theorem n11888_0_0j8 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t8
private theorem n11888_0_0j9 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11888_0_0v (by simp) n11888_0_0t9
private theorem n11888_0_0j4 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11888_valid endpointValue11889_valid endpointPass11888_4
private theorem n11888_0_0j10 : SpanFeatureComponent (atomOwner ⟨11888,by decide⟩) 140 (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11888_valid endpointValue11889_valid endpointPass11888_10
theorem atomReplay11888 : Numerics.SpanFeatureBounds (atomOwner ⟨11888,by decide⟩) (atomSpan ⟨11888,by decide⟩) (atomLeft ⟨11888,by decide⟩) (atomRight ⟨11888,by decide⟩) := by
  have hs : atomSpan ⟨11888,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11888,by decide⟩ = (⟨794661541,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11888,by decide⟩ = (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11888_0_0j0
  · exact n11888_0_0j1
  · exact n11888_0_0j2
  · exact n11888_0_0j3
  · exact n11888_0_0j4
  · exact n11888_0_0j5
  · exact n11888_0_0j6
  · exact n11888_0_0j7
  · exact n11888_0_0j8
  · exact n11888_0_0j9
  · exact n11888_0_0j10
private theorem n11889_0_0j0 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t0
private theorem n11889_0_0j1 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t1
private theorem n11889_0_0j2 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t2
private theorem n11889_0_0j3 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t3
private theorem n11889_0_0j5 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t5
private theorem n11889_0_0j6 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11889_0_0v (fun _ => activeSpan140) n11889_0_0t6
private theorem n11889_0_0j7 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t7
private theorem n11889_0_0j8 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t8
private theorem n11889_0_0j9 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11889_0_0v (by simp) n11889_0_0t9
private theorem n11889_0_0j4 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11889_valid endpointValue11890_valid endpointPass11889_4
private theorem n11889_0_0j10 : SpanFeatureComponent (atomOwner ⟨11889,by decide⟩) 140 (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) (⟨7760573,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11889_valid endpointValue11890_valid endpointPass11889_10
theorem atomReplay11889 : Numerics.SpanFeatureBounds (atomOwner ⟨11889,by decide⟩) (atomSpan ⟨11889,by decide⟩) (atomLeft ⟨11889,by decide⟩) (atomRight ⟨11889,by decide⟩) := by
  have hs : atomSpan ⟨11889,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11889,by decide⟩ = (⟨1177292003,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11889,by decide⟩ = (⟨7760573,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11889_0_0j0
  · exact n11889_0_0j1
  · exact n11889_0_0j2
  · exact n11889_0_0j3
  · exact n11889_0_0j4
  · exact n11889_0_0j5
  · exact n11889_0_0j6
  · exact n11889_0_0j7
  · exact n11889_0_0j8
  · exact n11889_0_0j9
  · exact n11889_0_0j10
private theorem n11890_0_0j0 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t0
private theorem n11890_0_0j1 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t1
private theorem n11890_0_0j2 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t2
private theorem n11890_0_0j3 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t3
private theorem n11890_0_0j5 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t5
private theorem n11890_0_0j6 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11890_0_0v (fun _ => activeSpan140) n11890_0_0t6
private theorem n11890_0_0j7 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t7
private theorem n11890_0_0j8 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t8
private theorem n11890_0_0j9 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11890_0_0v (by simp) n11890_0_0t9
private theorem n11890_0_0j4 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11890_valid endpointValue11891_valid endpointPass11890_4
private theorem n11890_0_0j10 : SpanFeatureComponent (atomOwner ⟨11890,by decide⟩) 140 (⟨7760573,11059200,by decide,by decide⟩ : ℚ) (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11890_valid endpointValue11891_valid endpointPass11890_10
theorem atomReplay11890 : Numerics.SpanFeatureBounds (atomOwner ⟨11890,by decide⟩) (atomSpan ⟨11890,by decide⟩) (atomLeft ⟨11890,by decide⟩) (atomRight ⟨11890,by decide⟩) := by
  have hs : atomSpan ⟨11890,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11890,by decide⟩ = (⟨7760573,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11890,by decide⟩ = (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11890_0_0j0
  · exact n11890_0_0j1
  · exact n11890_0_0j2
  · exact n11890_0_0j3
  · exact n11890_0_0j4
  · exact n11890_0_0j5
  · exact n11890_0_0j6
  · exact n11890_0_0j7
  · exact n11890_0_0j8
  · exact n11890_0_0j9
  · exact n11890_0_0j10
private theorem n11891_0_0j0 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t0
private theorem n11891_0_0j1 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t1
private theorem n11891_0_0j2 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t2
private theorem n11891_0_0j3 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t3
private theorem n11891_0_0j5 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t5
private theorem n11891_0_0j6 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11891_0_0v (fun _ => activeSpan140) n11891_0_0t6
private theorem n11891_0_0j7 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t7
private theorem n11891_0_0j8 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t8
private theorem n11891_0_0j9 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11891_0_0v (by simp) n11891_0_0t9
private theorem n11891_0_0j4 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11891_valid endpointValue11892_valid endpointPass11891_4
private theorem n11891_0_0j10 : SpanFeatureComponent (atomOwner ⟨11891,by decide⟩) 140 (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) (⟨147167381,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11891_valid endpointValue11892_valid endpointPass11891_10
theorem atomReplay11891 : Numerics.SpanFeatureBounds (atomOwner ⟨11891,by decide⟩) (atomSpan ⟨11891,by decide⟩) (atomLeft ⟨11891,by decide⟩) (atomRight ⟨11891,by decide⟩) := by
  have hs : atomSpan ⟨11891,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11891,by decide⟩ = (⟨6357546083,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11891,by decide⟩ = (⟨147167381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11891_0_0j0
  · exact n11891_0_0j1
  · exact n11891_0_0j2
  · exact n11891_0_0j3
  · exact n11891_0_0j4
  · exact n11891_0_0j5
  · exact n11891_0_0j6
  · exact n11891_0_0j7
  · exact n11891_0_0j8
  · exact n11891_0_0j9
  · exact n11891_0_0j10
private theorem n11892_0_0j0 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t0
private theorem n11892_0_0j1 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t1
private theorem n11892_0_0j2 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t2
private theorem n11892_0_0j3 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t3
private theorem n11892_0_0j5 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t5
private theorem n11892_0_0j6 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11892_0_0v (fun _ => activeSpan140) n11892_0_0t6
private theorem n11892_0_0j7 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t7
private theorem n11892_0_0j8 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t8
private theorem n11892_0_0j9 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11892_0_0v (by simp) n11892_0_0t9
private theorem n11892_0_0j4 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11892_valid endpointValue11893_valid endpointPass11892_4
private theorem n11892_0_0j10 : SpanFeatureComponent (atomOwner ⟨11892,by decide⟩) 140 (⟨147167381,209715200,by decide,by decide⟩ : ℚ) (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11892_valid endpointValue11893_valid endpointPass11892_10
theorem atomReplay11892 : Numerics.SpanFeatureBounds (atomOwner ⟨11892,by decide⟩) (atomSpan ⟨11892,by decide⟩) (atomLeft ⟨11892,by decide⟩) (atomRight ⟨11892,by decide⟩) := by
  have hs : atomSpan ⟨11892,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11892,by decide⟩ = (⟨147167381,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11892,by decide⟩ = (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11892_0_0j0
  · exact n11892_0_0j1
  · exact n11892_0_0j2
  · exact n11892_0_0j3
  · exact n11892_0_0j4
  · exact n11892_0_0j5
  · exact n11892_0_0j6
  · exact n11892_0_0j7
  · exact n11892_0_0j8
  · exact n11892_0_0j9
  · exact n11892_0_0j10
private theorem n11893_0_0j0 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t0
private theorem n11893_0_0j1 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t1
private theorem n11893_0_0j2 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t2
private theorem n11893_0_0j3 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t3
private theorem n11893_0_0j5 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t5
private theorem n11893_0_0j6 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11893_0_0v (fun _ => activeSpan140) n11893_0_0t6
private theorem n11893_0_0j7 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t7
private theorem n11893_0_0j8 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t8
private theorem n11893_0_0j9 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11893_0_0v (by simp) n11893_0_0t9
private theorem n11893_0_0j4 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11893_valid endpointValue11894_valid endpointPass11893_4
private theorem n11893_0_0j10 : SpanFeatureComponent (atomOwner ⟨11893,by decide⟩) 140 (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) (⟨496703179,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11893_valid endpointValue11894_valid endpointPass11893_10
theorem atomReplay11893 : Numerics.SpanFeatureBounds (atomOwner ⟨11893,by decide⟩) (atomSpan ⟨11893,by decide⟩) (atomLeft ⟨11893,by decide⟩) (atomRight ⟨11893,by decide⟩) := by
  have hs : atomSpan ⟨11893,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11893,by decide⟩ = (⟨6357715729,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11893,by decide⟩ = (⟨496703179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11893_0_0j0
  · exact n11893_0_0j1
  · exact n11893_0_0j2
  · exact n11893_0_0j3
  · exact n11893_0_0j4
  · exact n11893_0_0j5
  · exact n11893_0_0j6
  · exact n11893_0_0j7
  · exact n11893_0_0j8
  · exact n11893_0_0j9
  · exact n11893_0_0j10
private theorem n11894_0_0j0 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t0
private theorem n11894_0_0j1 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t1
private theorem n11894_0_0j2 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t2
private theorem n11894_0_0j3 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t3
private theorem n11894_0_0j5 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t5
private theorem n11894_0_0j6 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11894_0_0v (fun _ => activeSpan140) n11894_0_0t6
private theorem n11894_0_0j7 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t7
private theorem n11894_0_0j8 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t8
private theorem n11894_0_0j9 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11894_0_0v (by simp) n11894_0_0t9
private theorem n11894_0_0j4 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11894_valid endpointValue11895_valid endpointPass11894_4
private theorem n11894_0_0j10 : SpanFeatureComponent (atomOwner ⟨11894,by decide⟩) 140 (⟨496703179,707788800,by decide,by decide⟩ : ℚ) (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11894_valid endpointValue11895_valid endpointPass11894_10
theorem atomReplay11894 : Numerics.SpanFeatureBounds (atomOwner ⟨11894,by decide⟩) (atomSpan ⟨11894,by decide⟩) (atomLeft ⟨11894,by decide⟩) (atomRight ⟨11894,by decide⟩) := by
  have hs : atomSpan ⟨11894,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11894,by decide⟩ = (⟨496703179,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11894,by decide⟩ = (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11894_0_0j0
  · exact n11894_0_0j1
  · exact n11894_0_0j2
  · exact n11894_0_0j3
  · exact n11894_0_0j4
  · exact n11894_0_0j5
  · exact n11894_0_0j6
  · exact n11894_0_0j7
  · exact n11894_0_0j8
  · exact n11894_0_0j9
  · exact n11894_0_0j10
private theorem n11895_0_0j0 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t0
private theorem n11895_0_0j1 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t1
private theorem n11895_0_0j2 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t2
private theorem n11895_0_0j3 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t3
private theorem n11895_0_0j5 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t5
private theorem n11895_0_0j6 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11895_0_0v (fun _ => activeSpan140) n11895_0_0t6
private theorem n11895_0_0j7 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t7
private theorem n11895_0_0j8 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t8
private theorem n11895_0_0j9 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11895_0_0v (by simp) n11895_0_0t9
private theorem n11895_0_0j4 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11895_valid endpointValue11896_valid endpointPass11895_4
private theorem n11895_0_0j10 : SpanFeatureComponent (atomOwner ⟨11895,by decide⟩) 140 (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11895_valid endpointValue11896_valid endpointPass11895_10
theorem atomReplay11895 : Numerics.SpanFeatureBounds (atomOwner ⟨11895,by decide⟩) (atomSpan ⟨11895,by decide⟩) (atomLeft ⟨11895,by decide⟩) (atomRight ⟨11895,by decide⟩) := by
  have hs : atomSpan ⟨11895,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11895,by decide⟩ = (⟨1177386249,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11895,by decide⟩ = (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11895_0_0j0
  · exact n11895_0_0j1
  · exact n11895_0_0j2
  · exact n11895_0_0j3
  · exact n11895_0_0j4
  · exact n11895_0_0j5
  · exact n11895_0_0j6
  · exact n11895_0_0j7
  · exact n11895_0_0j8
  · exact n11895_0_0j9
  · exact n11895_0_0j10
private theorem n11896_0_0j0 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t0
private theorem n11896_0_0j1 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t1
private theorem n11896_0_0j2 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t2
private theorem n11896_0_0j3 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t3
private theorem n11896_0_0j5 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t5
private theorem n11896_0_0j6 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11896_0_0v (fun _ => activeSpan140) n11896_0_0t6
private theorem n11896_0_0j7 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t7
private theorem n11896_0_0j8 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t8
private theorem n11896_0_0j9 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11896_0_0v (by simp) n11896_0_0t9
private theorem n11896_0_0j4 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11896_valid endpointValue11897_valid endpointPass11896_4
private theorem n11896_0_0j10 : SpanFeatureComponent (atomOwner ⟨11896,by decide⟩) 140 (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11896_valid endpointValue11897_valid endpointPass11896_10
theorem atomReplay11896 : Numerics.SpanFeatureBounds (atomOwner ⟨11896,by decide⟩) (atomSpan ⟨11896,by decide⟩) (atomLeft ⟨11896,by decide⟩) (atomRight ⟨11896,by decide⟩) := by
  have hs : atomSpan ⟨11896,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11896,by decide⟩ = (⟨794746361,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11896,by decide⟩ = (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11896_0_0j0
  · exact n11896_0_0j1
  · exact n11896_0_0j2
  · exact n11896_0_0j3
  · exact n11896_0_0j4
  · exact n11896_0_0j5
  · exact n11896_0_0j6
  · exact n11896_0_0j7
  · exact n11896_0_0j8
  · exact n11896_0_0j9
  · exact n11896_0_0j10
private theorem n11897_0_0j0 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t0
private theorem n11897_0_0j1 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t1
private theorem n11897_0_0j2 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t2
private theorem n11897_0_0j3 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t3
private theorem n11897_0_0j5 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t5
private theorem n11897_0_0j6 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11897_0_0v (fun _ => activeSpan140) n11897_0_0t6
private theorem n11897_0_0j7 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t7
private theorem n11897_0_0j8 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t8
private theorem n11897_0_0j9 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11897_0_0v (by simp) n11897_0_0t9
private theorem n11897_0_0j4 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11897_valid endpointValue11898_valid endpointPass11897_4
private theorem n11897_0_0j10 : SpanFeatureComponent (atomOwner ⟨11897,by decide⟩) 140 (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) (⟨91987,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11897_valid endpointValue11898_valid endpointPass11897_10
theorem atomReplay11897 : Numerics.SpanFeatureBounds (atomOwner ⟨11897,by decide⟩) (atomSpan ⟨11897,by decide⟩) (atomLeft ⟨11897,by decide⟩) (atomRight ⟨11897,by decide⟩) := by
  have hs : atomSpan ⟨11897,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11897,by decide⟩ = (⟨31790280601,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11897,by decide⟩ = (⟨91987,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11897_0_0j0
  · exact n11897_0_0j1
  · exact n11897_0_0j2
  · exact n11897_0_0j3
  · exact n11897_0_0j4
  · exact n11897_0_0j5
  · exact n11897_0_0j6
  · exact n11897_0_0j7
  · exact n11897_0_0j8
  · exact n11897_0_0j9
  · exact n11897_0_0j10
private theorem n11898_0_0j0 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t0
private theorem n11898_0_0j1 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t1
private theorem n11898_0_0j2 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t2
private theorem n11898_0_0j3 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t3
private theorem n11898_0_0j5 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t5
private theorem n11898_0_0j6 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11898_0_0v (fun _ => activeSpan140) n11898_0_0t6
private theorem n11898_0_0j7 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t7
private theorem n11898_0_0j8 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t8
private theorem n11898_0_0j9 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11898_0_0v (by simp) n11898_0_0t9
private theorem n11898_0_0j4 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11898_valid endpointValue11899_valid endpointPass11898_4
private theorem n11898_0_0j10 : SpanFeatureComponent (atomOwner ⟨11898,by decide⟩) 140 (⟨91987,131072,by decide,by decide⟩ : ℚ) (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11898_valid endpointValue11899_valid endpointPass11898_10
theorem atomReplay11898 : Numerics.SpanFeatureBounds (atomOwner ⟨11898,by decide⟩) (atomSpan ⟨11898,by decide⟩) (atomLeft ⟨11898,by decide⟩) (atomRight ⟨11898,by decide⟩) := by
  have hs : atomSpan ⟨11898,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11898,by decide⟩ = (⟨91987,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11898,by decide⟩ = (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11898_0_0j0
  · exact n11898_0_0j1
  · exact n11898_0_0j2
  · exact n11898_0_0j3
  · exact n11898_0_0j4
  · exact n11898_0_0j5
  · exact n11898_0_0j6
  · exact n11898_0_0j7
  · exact n11898_0_0j8
  · exact n11898_0_0j9
  · exact n11898_0_0j10
private theorem n11899_0_0j0 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t0
private theorem n11899_0_0j1 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t1
private theorem n11899_0_0j2 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t2
private theorem n11899_0_0j3 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t3
private theorem n11899_0_0j5 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t5
private theorem n11899_0_0j6 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11899_0_0v (fun _ => activeSpan140) n11899_0_0t6
private theorem n11899_0_0j7 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t7
private theorem n11899_0_0j8 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t8
private theorem n11899_0_0j9 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11899_0_0v (by simp) n11899_0_0t9
private theorem n11899_0_0j4 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11899_valid endpointValue11900_valid endpointPass11899_4
private theorem n11899_0_0j10 : SpanFeatureComponent (atomOwner ⟨11899,by decide⟩) 140 (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11899_valid endpointValue11900_valid endpointPass11899_10
theorem atomReplay11899 : Numerics.SpanFeatureBounds (atomOwner ⟨11899,by decide⟩) (atomSpan ⟨11899,by decide⟩) (atomLeft ⟨11899,by decide⟩) (atomRight ⟨11899,by decide⟩) := by
  have hs : atomSpan ⟨11899,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11899,by decide⟩ = (⟨31791134231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11899,by decide⟩ = (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11899_0_0j0
  · exact n11899_0_0j1
  · exact n11899_0_0j2
  · exact n11899_0_0j3
  · exact n11899_0_0j4
  · exact n11899_0_0j5
  · exact n11899_0_0j6
  · exact n11899_0_0j7
  · exact n11899_0_0j8
  · exact n11899_0_0j9
  · exact n11899_0_0j10
private theorem n11900_0_0j0 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t0
private theorem n11900_0_0j1 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t1
private theorem n11900_0_0j2 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t2
private theorem n11900_0_0j3 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t3
private theorem n11900_0_0j5 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t5
private theorem n11900_0_0j6 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11900_0_0v (fun _ => activeSpan140) n11900_0_0t6
private theorem n11900_0_0j7 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t7
private theorem n11900_0_0j8 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t8
private theorem n11900_0_0j9 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11900_0_0v (by simp) n11900_0_0t9
private theorem n11900_0_0j4 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11900_valid endpointValue11901_valid endpointPass11900_4
private theorem n11900_0_0j10 : SpanFeatureComponent (atomOwner ⟨11900,by decide⟩) 140 (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) (⟨235496219,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11900_valid endpointValue11901_valid endpointPass11900_10
theorem atomReplay11900 : Numerics.SpanFeatureBounds (atomOwner ⟨11900,by decide⟩) (atomSpan ⟨11900,by decide⟩) (atomLeft ⟨11900,by decide⟩) (atomRight ⟨11900,by decide⟩) := by
  have hs : atomSpan ⟨11900,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11900,by decide⟩ = (⟨3973945211,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11900,by decide⟩ = (⟨235496219,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11900_0_0j0
  · exact n11900_0_0j1
  · exact n11900_0_0j2
  · exact n11900_0_0j3
  · exact n11900_0_0j4
  · exact n11900_0_0j5
  · exact n11900_0_0j6
  · exact n11900_0_0j7
  · exact n11900_0_0j8
  · exact n11900_0_0j9
  · exact n11900_0_0j10
private theorem n11901_0_0j0 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t0
private theorem n11901_0_0j1 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t1
private theorem n11901_0_0j2 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t2
private theorem n11901_0_0j3 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t3
private theorem n11901_0_0j5 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t5
private theorem n11901_0_0j6 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11901_0_0v (fun _ => activeSpan140) n11901_0_0t6
private theorem n11901_0_0j7 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t7
private theorem n11901_0_0j8 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t8
private theorem n11901_0_0j9 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11901_0_0v (by simp) n11901_0_0t9
private theorem n11901_0_0j4 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11901_valid endpointValue11902_valid endpointPass11901_4
private theorem n11901_0_0j10 : SpanFeatureComponent (atomOwner ⟨11901,by decide⟩) 140 (⟨235496219,335544320,by decide,by decide⟩ : ℚ) (⟨496756529,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11901_valid endpointValue11902_valid endpointPass11901_10
theorem atomReplay11901 : Numerics.SpanFeatureBounds (atomOwner ⟨11901,by decide⟩) (atomSpan ⟨11901,by decide⟩) (atomLeft ⟨11901,by decide⟩) (atomRight ⟨11901,by decide⟩) := by
  have hs : atomSpan ⟨11901,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11901,by decide⟩ = (⟨235496219,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11901,by decide⟩ = (⟨496756529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11901_0_0j0
  · exact n11901_0_0j1
  · exact n11901_0_0j2
  · exact n11901_0_0j3
  · exact n11901_0_0j4
  · exact n11901_0_0j5
  · exact n11901_0_0j6
  · exact n11901_0_0j7
  · exact n11901_0_0j8
  · exact n11901_0_0j9
  · exact n11901_0_0j10
private theorem n11902_0_0j0 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t0
private theorem n11902_0_0j1 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t1
private theorem n11902_0_0j2 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t2
private theorem n11902_0_0j3 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t3
private theorem n11902_0_0j5 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t5
private theorem n11902_0_0j6 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11902_0_0v (fun _ => activeSpan140) n11902_0_0t6
private theorem n11902_0_0j7 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t7
private theorem n11902_0_0j8 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t8
private theorem n11902_0_0j9 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11902_0_0v (by simp) n11902_0_0t9
private theorem n11902_0_0j4 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11902_valid endpointValue11903_valid endpointPass11902_4
private theorem n11902_0_0j10 : SpanFeatureComponent (atomOwner ⟨11902,by decide⟩) 140 (⟨496756529,707788800,by decide,by decide⟩ : ℚ) (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11902_valid endpointValue11903_valid endpointPass11902_10
theorem atomReplay11902 : Numerics.SpanFeatureBounds (atomOwner ⟨11902,by decide⟩) (atomSpan ⟨11902,by decide⟩) (atomLeft ⟨11902,by decide⟩) (atomRight ⟨11902,by decide⟩) := by
  have hs : atomSpan ⟨11902,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11902,by decide⟩ = (⟨496756529,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11902,by decide⟩ = (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11902_0_0j0
  · exact n11902_0_0j1
  · exact n11902_0_0j2
  · exact n11902_0_0j3
  · exact n11902_0_0j4
  · exact n11902_0_0j5
  · exact n11902_0_0j6
  · exact n11902_0_0j7
  · exact n11902_0_0j8
  · exact n11902_0_0j9
  · exact n11902_0_0j10
private theorem n11903_0_0j0 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t0
private theorem n11903_0_0j1 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t1
private theorem n11903_0_0j2 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t2
private theorem n11903_0_0j3 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t3
private theorem n11903_0_0j5 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t5
private theorem n11903_0_0j6 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11903_0_0v (fun _ => activeSpan140) n11903_0_0t6
private theorem n11903_0_0j7 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t7
private theorem n11903_0_0j8 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t8
private theorem n11903_0_0j9 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11903_0_0v (by simp) n11903_0_0t9
private theorem n11903_0_0j4 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11903_valid endpointValue11904_valid endpointPass11903_4
private theorem n11903_0_0j10 : SpanFeatureComponent (atomOwner ⟨11903,by decide⟩) 140 (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) (⟨147191091,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11903_valid endpointValue11904_valid endpointPass11903_10
theorem atomReplay11903 : Numerics.SpanFeatureBounds (atomOwner ⟨11903,by decide⟩) (atomSpan ⟨11903,by decide⟩) (atomLeft ⟨11903,by decide⟩) (atomRight ⟨11903,by decide⟩) := by
  have hs : atomSpan ⟨11903,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11903,by decide⟩ = (⟨6358569311,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11903,by decide⟩ = (⟨147191091,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11903_0_0j0
  · exact n11903_0_0j1
  · exact n11903_0_0j2
  · exact n11903_0_0j3
  · exact n11903_0_0j4
  · exact n11903_0_0j5
  · exact n11903_0_0j6
  · exact n11903_0_0j7
  · exact n11903_0_0j8
  · exact n11903_0_0j9
  · exact n11903_0_0j10

theorem replayPart371 : CoversIndices AtomReplayed 11872 11904 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11872 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11872
  · intro h
    exact atomReplay11873
  · intro h
    exact atomReplay11874
  · intro h
    exact atomReplay11875
  · intro h
    exact atomReplay11876
  · intro h
    exact atomReplay11877
  · intro h
    exact atomReplay11878
  · intro h
    exact atomReplay11879
  · intro h
    exact atomReplay11880
  · intro h
    exact atomReplay11881
  · intro h
    exact atomReplay11882
  · intro h
    exact atomReplay11883
  · intro h
    exact atomReplay11884
  · intro h
    exact atomReplay11885
  · intro h
    exact atomReplay11886
  · intro h
    exact atomReplay11887
  · intro h
    exact atomReplay11888
  · intro h
    exact atomReplay11889
  · intro h
    exact atomReplay11890
  · intro h
    exact atomReplay11891
  · intro h
    exact atomReplay11892
  · intro h
    exact atomReplay11893
  · intro h
    exact atomReplay11894
  · intro h
    exact atomReplay11895
  · intro h
    exact atomReplay11896
  · intro h
    exact atomReplay11897
  · intro h
    exact atomReplay11898
  · intro h
    exact atomReplay11899
  · intro h
    exact atomReplay11900
  · intro h
    exact atomReplay11901
  · intro h
    exact atomReplay11902
  · intro h
    exact atomReplay11903
end Frankl.CertificateFeature
