import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part154
import Frankl.CertificateFeatureReplay.Part152
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4928_0_0j0 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t0
private theorem n4928_0_0j1 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t1
private theorem n4928_0_0j2 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t2
private theorem n4928_0_0j3 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t3
private theorem n4928_0_0j5 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t5
private theorem n4928_0_0j6 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4928_0_0v (fun _ => activeSpan128) n4928_0_0t6
private theorem n4928_0_0j7 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t7
private theorem n4928_0_0j8 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t8
private theorem n4928_0_0j9 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4928_0_0v (by simp) n4928_0_0t9
private theorem n4928_0_0j4 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4928_valid endpointValue4929_valid endpointPass4928_4
private theorem n4928_0_0j10 : SpanFeatureComponent (atomOwner ⟨4928,by decide⟩) 128 (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4928_valid endpointValue4929_valid endpointPass4928_10
theorem atomReplay4928 : Numerics.SpanFeatureBounds (atomOwner ⟨4928,by decide⟩) (atomSpan ⟨4928,by decide⟩) (atomLeft ⟨4928,by decide⟩) (atomRight ⟨4928,by decide⟩) := by
  have hs : atomSpan ⟨4928,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4928,by decide⟩ = (⟨29006124119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4928,by decide⟩ = (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4928_0_0j0
  · exact n4928_0_0j1
  · exact n4928_0_0j2
  · exact n4928_0_0j3
  · exact n4928_0_0j4
  · exact n4928_0_0j5
  · exact n4928_0_0j6
  · exact n4928_0_0j7
  · exact n4928_0_0j8
  · exact n4928_0_0j9
  · exact n4928_0_0j10
private theorem n4929_0_0j0 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t0
private theorem n4929_0_0j1 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t1
private theorem n4929_0_0j2 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t2
private theorem n4929_0_0j3 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t3
private theorem n4929_0_0j5 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t5
private theorem n4929_0_0j6 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4929_0_0v (fun _ => activeSpan128) n4929_0_0t6
private theorem n4929_0_0j7 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t7
private theorem n4929_0_0j8 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t8
private theorem n4929_0_0j9 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4929_0_0v (by simp) n4929_0_0t9
private theorem n4929_0_0j4 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4929_valid endpointValue4930_valid endpointPass4929_4
private theorem n4929_0_0j10 : SpanFeatureComponent (atomOwner ⟨4929,by decide⟩) 128 (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4929_valid endpointValue4930_valid endpointPass4929_10
theorem atomReplay4929 : Numerics.SpanFeatureBounds (atomOwner ⟨4929,by decide⟩) (atomSpan ⟨4929,by decide⟩) (atomLeft ⟨4929,by decide⟩) (atomRight ⟨4929,by decide⟩) := by
  have hs : atomSpan ⟨4929,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4929,by decide⟩ = (⟨3625794971,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4929,by decide⟩ = (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4929_0_0j0
  · exact n4929_0_0j1
  · exact n4929_0_0j2
  · exact n4929_0_0j3
  · exact n4929_0_0j4
  · exact n4929_0_0j5
  · exact n4929_0_0j6
  · exact n4929_0_0j7
  · exact n4929_0_0j8
  · exact n4929_0_0j9
  · exact n4929_0_0j10
private theorem n4930_0_0j0 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t0
private theorem n4930_0_0j1 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t1
private theorem n4930_0_0j2 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t2
private theorem n4930_0_0j3 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t3
private theorem n4930_0_0j5 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t5
private theorem n4930_0_0j6 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4930_0_0v (fun _ => activeSpan128) n4930_0_0t6
private theorem n4930_0_0j7 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t7
private theorem n4930_0_0j8 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t8
private theorem n4930_0_0j9 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4930_0_0v (by simp) n4930_0_0t9
private theorem n4930_0_0j4 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4930_valid endpointValue4931_valid endpointPass4930_4
private theorem n4930_0_0j10 : SpanFeatureComponent (atomOwner ⟨4930,by decide⟩) 128 (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) (⟨453231809,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4930_valid endpointValue4931_valid endpointPass4930_10
theorem atomReplay4930 : Numerics.SpanFeatureBounds (atomOwner ⟨4930,by decide⟩) (atomSpan ⟨4930,by decide⟩) (atomLeft ⟨4930,by decide⟩) (atomRight ⟨4930,by decide⟩) := by
  have hs : atomSpan ⟨4930,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4930,by decide⟩ = (⟨1074318407,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4930,by decide⟩ = (⟨453231809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4930_0_0j0
  · exact n4930_0_0j1
  · exact n4930_0_0j2
  · exact n4930_0_0j3
  · exact n4930_0_0j4
  · exact n4930_0_0j5
  · exact n4930_0_0j6
  · exact n4930_0_0j7
  · exact n4930_0_0j8
  · exact n4930_0_0j9
  · exact n4930_0_0j10
private theorem n4931_0_0j0 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t0
private theorem n4931_0_0j1 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t1
private theorem n4931_0_0j2 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t2
private theorem n4931_0_0j3 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t3
private theorem n4931_0_0j5 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t5
private theorem n4931_0_0j6 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4931_0_0v (fun _ => activeSpan128) n4931_0_0t6
private theorem n4931_0_0j7 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t7
private theorem n4931_0_0j8 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t8
private theorem n4931_0_0j9 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4931_0_0v (by simp) n4931_0_0t9
private theorem n4931_0_0j4 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4931_valid endpointValue4932_valid endpointPass4931_4
private theorem n4931_0_0j10 : SpanFeatureComponent (atomOwner ⟨4931,by decide⟩) 128 (⟨453231809,707788800,by decide,by decide⟩ : ℚ) (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4931_valid endpointValue4932_valid endpointPass4931_10
theorem atomReplay4931 : Numerics.SpanFeatureBounds (atomOwner ⟨4931,by decide⟩) (atomSpan ⟨4931,by decide⟩) (atomLeft ⟨4931,by decide⟩) (atomRight ⟨4931,by decide⟩) := by
  have hs : atomSpan ⟨4931,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4931,by decide⟩ = (⟨453231809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4931,by decide⟩ = (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4931_0_0j0
  · exact n4931_0_0j1
  · exact n4931_0_0j2
  · exact n4931_0_0j3
  · exact n4931_0_0j4
  · exact n4931_0_0j5
  · exact n4931_0_0j6
  · exact n4931_0_0j7
  · exact n4931_0_0j8
  · exact n4931_0_0j9
  · exact n4931_0_0j10
private theorem n4932_0_0j0 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t0
private theorem n4932_0_0j1 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t1
private theorem n4932_0_0j2 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t2
private theorem n4932_0_0j3 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t3
private theorem n4932_0_0j5 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t5
private theorem n4932_0_0j6 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4932_0_0v (fun _ => activeSpan128) n4932_0_0t6
private theorem n4932_0_0j7 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t7
private theorem n4932_0_0j8 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t8
private theorem n4932_0_0j9 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4932_0_0v (by simp) n4932_0_0t9
private theorem n4932_0_0j4 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4932_valid endpointValue4933_valid endpointPass4932_4
private theorem n4932_0_0j10 : SpanFeatureComponent (atomOwner ⟨4932,by decide⟩) 128 (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) (⟨134293139,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4932_valid endpointValue4933_valid endpointPass4932_10
theorem atomReplay4932 : Numerics.SpanFeatureBounds (atomOwner ⟨4932,by decide⟩) (atomSpan ⟨4932,by decide⟩) (atomLeft ⟨4932,by decide⟩) (atomRight ⟨4932,by decide⟩) := by
  have hs : atomSpan ⟨4932,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4932,by decide⟩ = (⟨29007076123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4932,by decide⟩ = (⟨134293139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4932_0_0j0
  · exact n4932_0_0j1
  · exact n4932_0_0j2
  · exact n4932_0_0j3
  · exact n4932_0_0j4
  · exact n4932_0_0j5
  · exact n4932_0_0j6
  · exact n4932_0_0j7
  · exact n4932_0_0j8
  · exact n4932_0_0j9
  · exact n4932_0_0j10
private theorem n4933_0_0j0 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t0
private theorem n4933_0_0j1 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t1
private theorem n4933_0_0j2 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t2
private theorem n4933_0_0j3 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t3
private theorem n4933_0_0j5 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t5
private theorem n4933_0_0j6 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4933_0_0v (fun _ => activeSpan128) n4933_0_0t6
private theorem n4933_0_0j7 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t7
private theorem n4933_0_0j8 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t8
private theorem n4933_0_0j9 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4933_0_0v (by simp) n4933_0_0t9
private theorem n4933_0_0j4 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4933_valid endpointValue4934_valid endpointPass4933_4
private theorem n4933_0_0j10 : SpanFeatureComponent (atomOwner ⟨4933,by decide⟩) 128 (⟨134293139,209715200,by decide,by decide⟩ : ℚ) (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4933_valid endpointValue4934_valid endpointPass4933_10
theorem atomReplay4933 : Numerics.SpanFeatureBounds (atomOwner ⟨4933,by decide⟩) (atomSpan ⟨4933,by decide⟩) (atomLeft ⟨4933,by decide⟩) (atomRight ⟨4933,by decide⟩) := by
  have hs : atomSpan ⟨4933,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4933,by decide⟩ = (⟨134293139,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4933,by decide⟩ = (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4933_0_0j0
  · exact n4933_0_0j1
  · exact n4933_0_0j2
  · exact n4933_0_0j3
  · exact n4933_0_0j4
  · exact n4933_0_0j5
  · exact n4933_0_0j6
  · exact n4933_0_0j7
  · exact n4933_0_0j8
  · exact n4933_0_0j9
  · exact n4933_0_0j10
private theorem n4934_0_0j0 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t0
private theorem n4934_0_0j1 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t1
private theorem n4934_0_0j2 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t2
private theorem n4934_0_0j3 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t3
private theorem n4934_0_0j5 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t5
private theorem n4934_0_0j6 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4934_0_0v (fun _ => activeSpan128) n4934_0_0t6
private theorem n4934_0_0j7 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t7
private theorem n4934_0_0j8 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t8
private theorem n4934_0_0j9 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4934_0_0v (by simp) n4934_0_0t9
private theorem n4934_0_0j4 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4934_valid endpointValue4935_valid endpointPass4934_4
private theorem n4934_0_0j10 : SpanFeatureComponent (atomOwner ⟨4934,by decide⟩) 128 (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) (⟨1729,2700,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4934_valid endpointValue4935_valid endpointPass4934_10
theorem atomReplay4934 : Numerics.SpanFeatureBounds (atomOwner ⟨4934,by decide⟩) (atomSpan ⟨4934,by decide⟩) (atomLeft ⟨4934,by decide⟩) (atomRight ⟨4934,by decide⟩) := by
  have hs : atomSpan ⟨4934,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4934,by decide⟩ = (⟨29007561473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4934,by decide⟩ = (⟨1729,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4934_0_0j0
  · exact n4934_0_0j1
  · exact n4934_0_0j2
  · exact n4934_0_0j3
  · exact n4934_0_0j4
  · exact n4934_0_0j5
  · exact n4934_0_0j6
  · exact n4934_0_0j7
  · exact n4934_0_0j8
  · exact n4934_0_0j9
  · exact n4934_0_0j10
private theorem n4935_0_0j0 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t0
private theorem n4935_0_0j1 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t1
private theorem n4935_0_0j2 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t2
private theorem n4935_0_0j3 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t3
private theorem n4935_0_0j5 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t5
private theorem n4935_0_0j6 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4935_0_0v (fun _ => activeSpan128) n4935_0_0t6
private theorem n4935_0_0j7 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t7
private theorem n4935_0_0j8 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t8
private theorem n4935_0_0j9 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4935_0_0v (by simp) n4935_0_0t9
private theorem n4935_0_0j4 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4935_valid endpointValue4936_valid endpointPass4935_4
private theorem n4935_0_0j10 : SpanFeatureComponent (atomOwner ⟨4935,by decide⟩) 128 (⟨1729,2700,by decide,by decide⟩ : ℚ) (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4935_valid endpointValue4936_valid endpointPass4935_10
theorem atomReplay4935 : Numerics.SpanFeatureBounds (atomOwner ⟨4935,by decide⟩) (atomSpan ⟨4935,by decide⟩) (atomLeft ⟨4935,by decide⟩) (atomRight ⟨4935,by decide⟩) := by
  have hs : atomSpan ⟨4935,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4935,by decide⟩ = (⟨1729,2700,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4935,by decide⟩ = (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4935_0_0j0
  · exact n4935_0_0j1
  · exact n4935_0_0j2
  · exact n4935_0_0j3
  · exact n4935_0_0j4
  · exact n4935_0_0j5
  · exact n4935_0_0j6
  · exact n4935_0_0j7
  · exact n4935_0_0j8
  · exact n4935_0_0j9
  · exact n4935_0_0j10
private theorem n4936_0_0j0 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t0
private theorem n4936_0_0j1 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t1
private theorem n4936_0_0j2 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t2
private theorem n4936_0_0j3 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t3
private theorem n4936_0_0j5 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t5
private theorem n4936_0_0j6 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4936_0_0v (fun _ => activeSpan128) n4936_0_0t6
private theorem n4936_0_0j7 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t7
private theorem n4936_0_0j8 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t8
private theorem n4936_0_0j9 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4936_0_0v (by simp) n4936_0_0t9
private theorem n4936_0_0j4 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4936_valid endpointValue4937_valid endpointPass4936_4
private theorem n4936_0_0j10 : SpanFeatureComponent (atomOwner ⟨4936,by decide⟩) 128 (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4936_valid endpointValue4937_valid endpointPass4936_10
theorem atomReplay4936 : Numerics.SpanFeatureBounds (atomOwner ⟨4936,by decide⟩) (atomSpan ⟨4936,by decide⟩) (atomLeft ⟨4936,by decide⟩) (atomRight ⟨4936,by decide⟩) := by
  have hs : atomSpan ⟨4936,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4936,by decide⟩ = (⟨1074372333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4936,by decide⟩ = (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4936_0_0j0
  · exact n4936_0_0j1
  · exact n4936_0_0j2
  · exact n4936_0_0j3
  · exact n4936_0_0j4
  · exact n4936_0_0j5
  · exact n4936_0_0j6
  · exact n4936_0_0j7
  · exact n4936_0_0j8
  · exact n4936_0_0j9
  · exact n4936_0_0j10
private theorem n4937_0_0j0 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t0
private theorem n4937_0_0j1 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t1
private theorem n4937_0_0j2 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t2
private theorem n4937_0_0j3 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t3
private theorem n4937_0_0j5 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t5
private theorem n4937_0_0j6 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4937_0_0v (fun _ => activeSpan128) n4937_0_0t6
private theorem n4937_0_0j7 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t7
private theorem n4937_0_0j8 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t8
private theorem n4937_0_0j9 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4937_0_0v (by simp) n4937_0_0t9
private theorem n4937_0_0j4 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4937_valid endpointValue4938_valid endpointPass4937_4
private theorem n4937_0_0j10 : SpanFeatureComponent (atomOwner ⟨4937,by decide⟩) 128 (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4937_valid endpointValue4938_valid endpointPass4937_10
theorem atomReplay4937 : Numerics.SpanFeatureBounds (atomOwner ⟨4937,by decide⟩) (atomSpan ⟨4937,by decide⟩) (atomLeft ⟨4937,by decide⟩) (atomRight ⟨4937,by decide⟩) := by
  have hs : atomSpan ⟨4937,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4937,by decide⟩ = (⟨3626037631,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4937,by decide⟩ = (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4937_0_0j0
  · exact n4937_0_0j1
  · exact n4937_0_0j2
  · exact n4937_0_0j3
  · exact n4937_0_0j4
  · exact n4937_0_0j5
  · exact n4937_0_0j6
  · exact n4937_0_0j7
  · exact n4937_0_0j8
  · exact n4937_0_0j9
  · exact n4937_0_0j10
private theorem n4938_0_0j0 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t0
private theorem n4938_0_0j1 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t1
private theorem n4938_0_0j2 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t2
private theorem n4938_0_0j3 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t3
private theorem n4938_0_0j5 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t5
private theorem n4938_0_0j6 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4938_0_0v (fun _ => activeSpan128) n4938_0_0t6
private theorem n4938_0_0j7 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t7
private theorem n4938_0_0j8 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t8
private theorem n4938_0_0j9 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4938_0_0v (by simp) n4938_0_0t9
private theorem n4938_0_0j4 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4938_valid endpointValue4939_valid endpointPass4938_4
private theorem n4938_0_0j10 : SpanFeatureComponent (atomOwner ⟨4938,by decide⟩) 128 (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) (⟨16787501,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4938_valid endpointValue4939_valid endpointPass4938_10
theorem atomReplay4938 : Numerics.SpanFeatureBounds (atomOwner ⟨4938,by decide⟩) (atomSpan ⟨4938,by decide⟩) (atomLeft ⟨4938,by decide⟩) (atomRight ⟨4938,by decide⟩) := by
  have hs : atomSpan ⟨4938,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4938,by decide⟩ = (⟨29008550629,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4938,by decide⟩ = (⟨16787501,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4938_0_0j0
  · exact n4938_0_0j1
  · exact n4938_0_0j2
  · exact n4938_0_0j3
  · exact n4938_0_0j4
  · exact n4938_0_0j5
  · exact n4938_0_0j6
  · exact n4938_0_0j7
  · exact n4938_0_0j8
  · exact n4938_0_0j9
  · exact n4938_0_0j10
private theorem n4939_0_0j0 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t0
private theorem n4939_0_0j1 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t1
private theorem n4939_0_0j2 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t2
private theorem n4939_0_0j3 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t3
private theorem n4939_0_0j5 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t5
private theorem n4939_0_0j6 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4939_0_0v (fun _ => activeSpan128) n4939_0_0t6
private theorem n4939_0_0j7 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t7
private theorem n4939_0_0j8 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t8
private theorem n4939_0_0j9 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4939_0_0v (by simp) n4939_0_0t9
private theorem n4939_0_0j4 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4939_valid endpointValue4940_valid endpointPass4939_4
private theorem n4939_0_0j10 : SpanFeatureComponent (atomOwner ⟨4939,by decide⟩) 128 (⟨16787501,26214400,by decide,by decide⟩ : ℚ) (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4939_valid endpointValue4940_valid endpointPass4939_10
theorem atomReplay4939 : Numerics.SpanFeatureBounds (atomOwner ⟨4939,by decide⟩) (atomSpan ⟨4939,by decide⟩) (atomLeft ⟨4939,by decide⟩) (atomRight ⟨4939,by decide⟩) := by
  have hs : atomSpan ⟨4939,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4939,by decide⟩ = (⟨16787501,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4939,by decide⟩ = (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4939_0_0j0
  · exact n4939_0_0j1
  · exact n4939_0_0j2
  · exact n4939_0_0j3
  · exact n4939_0_0j4
  · exact n4939_0_0j5
  · exact n4939_0_0j6
  · exact n4939_0_0j7
  · exact n4939_0_0j8
  · exact n4939_0_0j9
  · exact n4939_0_0j10
private theorem n4940_0_0j0 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t0
private theorem n4940_0_0j1 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t1
private theorem n4940_0_0j2 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t2
private theorem n4940_0_0j3 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t3
private theorem n4940_0_0j5 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t5
private theorem n4940_0_0j6 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4940_0_0v (fun _ => activeSpan128) n4940_0_0t6
private theorem n4940_0_0j7 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t7
private theorem n4940_0_0j8 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t8
private theorem n4940_0_0j9 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4940_0_0v (by simp) n4940_0_0t9
private theorem n4940_0_0j4 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4940_valid endpointValue4941_valid endpointPass4940_4
private theorem n4940_0_0j10 : SpanFeatureComponent (atomOwner ⟨4940,by decide⟩) 128 (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4940_valid endpointValue4941_valid endpointPass4940_10
theorem atomReplay4940 : Numerics.SpanFeatureBounds (atomOwner ⟨4940,by decide⟩) (atomSpan ⟨4940,by decide⟩) (atomLeft ⟨4940,by decide⟩) (atomRight ⟨4940,by decide⟩) := by
  have hs : atomSpan ⟨4940,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4940,by decide⟩ = (⟨29009054339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4940,by decide⟩ = (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4940_0_0j0
  · exact n4940_0_0j1
  · exact n4940_0_0j2
  · exact n4940_0_0j3
  · exact n4940_0_0j4
  · exact n4940_0_0j5
  · exact n4940_0_0j6
  · exact n4940_0_0j7
  · exact n4940_0_0j8
  · exact n4940_0_0j9
  · exact n4940_0_0j10
private theorem n4941_0_0j0 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t0
private theorem n4941_0_0j1 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t1
private theorem n4941_0_0j2 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t2
private theorem n4941_0_0j3 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t3
private theorem n4941_0_0j5 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t5
private theorem n4941_0_0j6 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4941_0_0v (fun _ => activeSpan128) n4941_0_0t6
private theorem n4941_0_0j7 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t7
private theorem n4941_0_0j8 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t8
private theorem n4941_0_0j9 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4941_0_0v (by simp) n4941_0_0t9
private theorem n4941_0_0j4 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4941_valid endpointValue4942_valid endpointPass4941_4
private theorem n4941_0_0j10 : SpanFeatureComponent (atomOwner ⟨4941,by decide⟩) 128 (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4941_valid endpointValue4942_valid endpointPass4941_10
theorem atomReplay4941 : Numerics.SpanFeatureBounds (atomOwner ⟨4941,by decide⟩) (atomSpan ⟨4941,by decide⟩) (atomLeft ⟨4941,by decide⟩) (atomRight ⟨4941,by decide⟩) := by
  have hs : atomSpan ⟨4941,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4941,by decide⟩ = (⟨3626163557,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4941,by decide⟩ = (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4941_0_0j0
  · exact n4941_0_0j1
  · exact n4941_0_0j2
  · exact n4941_0_0j3
  · exact n4941_0_0j4
  · exact n4941_0_0j5
  · exact n4941_0_0j6
  · exact n4941_0_0j7
  · exact n4941_0_0j8
  · exact n4941_0_0j9
  · exact n4941_0_0j10
private theorem n4942_0_0j0 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t0
private theorem n4942_0_0j1 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t1
private theorem n4942_0_0j2 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t2
private theorem n4942_0_0j3 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t3
private theorem n4942_0_0j5 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t5
private theorem n4942_0_0j6 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4942_0_0v (fun _ => activeSpan128) n4942_0_0t6
private theorem n4942_0_0j7 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t7
private theorem n4942_0_0j8 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t8
private theorem n4942_0_0j9 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4942_0_0v (by simp) n4942_0_0t9
private theorem n4942_0_0j4 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4942_valid endpointValue4943_valid endpointPass4942_4
private theorem n4942_0_0j10 : SpanFeatureComponent (atomOwner ⟨4942,by decide⟩) 128 (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) (⟨56659807,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4942_valid endpointValue4943_valid endpointPass4942_10
theorem atomReplay4942 : Numerics.SpanFeatureBounds (atomOwner ⟨4942,by decide⟩) (atomSpan ⟨4942,by decide⟩) (atomLeft ⟨4942,by decide⟩) (atomRight ⟨4942,by decide⟩) := by
  have hs : atomSpan ⟨4942,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4942,by decide⟩ = (⟨1074428299,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4942,by decide⟩ = (⟨56659807,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4942_0_0j0
  · exact n4942_0_0j1
  · exact n4942_0_0j2
  · exact n4942_0_0j3
  · exact n4942_0_0j4
  · exact n4942_0_0j5
  · exact n4942_0_0j6
  · exact n4942_0_0j7
  · exact n4942_0_0j8
  · exact n4942_0_0j9
  · exact n4942_0_0j10
private theorem n4943_0_0j0 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t0
private theorem n4943_0_0j1 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t1
private theorem n4943_0_0j2 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t2
private theorem n4943_0_0j3 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t3
private theorem n4943_0_0j5 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t5
private theorem n4943_0_0j6 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4943_0_0v (fun _ => activeSpan128) n4943_0_0t6
private theorem n4943_0_0j7 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t7
private theorem n4943_0_0j8 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t8
private theorem n4943_0_0j9 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4943_0_0v (by simp) n4943_0_0t9
private theorem n4943_0_0j4 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4943_valid endpointValue4944_valid endpointPass4943_4
private theorem n4943_0_0j10 : SpanFeatureComponent (atomOwner ⟨4943,by decide⟩) 128 (⟨56659807,88473600,by decide,by decide⟩ : ℚ) (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4943_valid endpointValue4944_valid endpointPass4943_10
theorem atomReplay4943 : Numerics.SpanFeatureBounds (atomOwner ⟨4943,by decide⟩) (atomSpan ⟨4943,by decide⟩) (atomLeft ⟨4943,by decide⟩) (atomRight ⟨4943,by decide⟩) := by
  have hs : atomSpan ⟨4943,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4943,by decide⟩ = (⟨56659807,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4943,by decide⟩ = (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4943_0_0j0
  · exact n4943_0_0j1
  · exact n4943_0_0j2
  · exact n4943_0_0j3
  · exact n4943_0_0j4
  · exact n4943_0_0j5
  · exact n4943_0_0j6
  · exact n4943_0_0j7
  · exact n4943_0_0j8
  · exact n4943_0_0j9
  · exact n4943_0_0j10
private theorem n4944_0_0j0 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t0
private theorem n4944_0_0j1 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t1
private theorem n4944_0_0j2 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t2
private theorem n4944_0_0j3 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t3
private theorem n4944_0_0j5 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t5
private theorem n4944_0_0j6 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4944_0_0v (fun _ => activeSpan128) n4944_0_0t6
private theorem n4944_0_0j7 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t7
private theorem n4944_0_0j8 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t8
private theorem n4944_0_0j9 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4944_0_0v (by simp) n4944_0_0t9
private theorem n4944_0_0j4 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4944_valid endpointValue4945_valid endpointPass4944_4
private theorem n4944_0_0j10 : SpanFeatureComponent (atomOwner ⟨4944,by decide⟩) 128 (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) (⟨134307129,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4944_valid endpointValue4945_valid endpointPass4944_10
theorem atomReplay4944 : Numerics.SpanFeatureBounds (atomOwner ⟨4944,by decide⟩) (atomSpan ⟨4944,by decide⟩) (atomLeft ⟨4944,by decide⟩) (atomRight ⟨4944,by decide⟩) := by
  have hs : atomSpan ⟨4944,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4944,by decide⟩ = (⟨29010079783,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4944,by decide⟩ = (⟨134307129,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4944_0_0j0
  · exact n4944_0_0j1
  · exact n4944_0_0j2
  · exact n4944_0_0j3
  · exact n4944_0_0j4
  · exact n4944_0_0j5
  · exact n4944_0_0j6
  · exact n4944_0_0j7
  · exact n4944_0_0j8
  · exact n4944_0_0j9
  · exact n4944_0_0j10
private theorem n4945_0_0j0 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t0
private theorem n4945_0_0j1 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t1
private theorem n4945_0_0j2 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t2
private theorem n4945_0_0j3 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t3
private theorem n4945_0_0j5 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t5
private theorem n4945_0_0j6 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4945_0_0v (fun _ => activeSpan128) n4945_0_0t6
private theorem n4945_0_0j7 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t7
private theorem n4945_0_0j8 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t8
private theorem n4945_0_0j9 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4945_0_0v (by simp) n4945_0_0t9
private theorem n4945_0_0j4 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4945_valid endpointValue4946_valid endpointPass4945_4
private theorem n4945_0_0j10 : SpanFeatureComponent (atomOwner ⟨4945,by decide⟩) 128 (⟨134307129,209715200,by decide,by decide⟩ : ℚ) (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4945_valid endpointValue4946_valid endpointPass4945_10
theorem atomReplay4945 : Numerics.SpanFeatureBounds (atomOwner ⟨4945,by decide⟩) (atomSpan ⟨4945,by decide⟩) (atomLeft ⟨4945,by decide⟩) (atomRight ⟨4945,by decide⟩) := by
  have hs : atomSpan ⟨4945,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4945,by decide⟩ = (⟨134307129,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4945,by decide⟩ = (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4945_0_0j0
  · exact n4945_0_0j1
  · exact n4945_0_0j2
  · exact n4945_0_0j3
  · exact n4945_0_0j4
  · exact n4945_0_0j5
  · exact n4945_0_0j6
  · exact n4945_0_0j7
  · exact n4945_0_0j8
  · exact n4945_0_0j9
  · exact n4945_0_0j10
private theorem n4946_0_0j0 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t0
private theorem n4946_0_0j1 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t1
private theorem n4946_0_0j2 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t2
private theorem n4946_0_0j3 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t3
private theorem n4946_0_0j5 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t5
private theorem n4946_0_0j6 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4946_0_0v (fun _ => activeSpan128) n4946_0_0t6
private theorem n4946_0_0j7 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t7
private theorem n4946_0_0j8 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t8
private theorem n4946_0_0j9 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4946_0_0v (by simp) n4946_0_0t9
private theorem n4946_0_0j4 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4946_valid endpointValue4947_valid endpointPass4946_4
private theorem n4946_0_0j10 : SpanFeatureComponent (atomOwner ⟨4946,by decide⟩) 128 (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) (⟨453294757,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4946_valid endpointValue4947_valid endpointPass4946_10
theorem atomReplay4946 : Numerics.SpanFeatureBounds (atomOwner ⟨4946,by decide⟩) (atomSpan ⟨4946,by decide⟩) (atomLeft ⟨4946,by decide⟩) (atomRight ⟨4946,by decide⟩) := by
  have hs : atomSpan ⟨4946,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4946,by decide⟩ = (⟨29010601421,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4946,by decide⟩ = (⟨453294757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4946_0_0j0
  · exact n4946_0_0j1
  · exact n4946_0_0j2
  · exact n4946_0_0j3
  · exact n4946_0_0j4
  · exact n4946_0_0j5
  · exact n4946_0_0j6
  · exact n4946_0_0j7
  · exact n4946_0_0j8
  · exact n4946_0_0j9
  · exact n4946_0_0j10
private theorem n4947_0_0j0 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t0
private theorem n4947_0_0j1 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t1
private theorem n4947_0_0j2 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t2
private theorem n4947_0_0j3 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t3
private theorem n4947_0_0j5 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t5
private theorem n4947_0_0j6 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4947_0_0v (fun _ => activeSpan128) n4947_0_0t6
private theorem n4947_0_0j7 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t7
private theorem n4947_0_0j8 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t8
private theorem n4947_0_0j9 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4947_0_0v (by simp) n4947_0_0t9
private theorem n4947_0_0j4 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4947_valid endpointValue4948_valid endpointPass4947_4
private theorem n4947_0_0j10 : SpanFeatureComponent (atomOwner ⟨4947,by decide⟩) 128 (⟨453294757,707788800,by decide,by decide⟩ : ℚ) (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4947_valid endpointValue4948_valid endpointPass4947_10
theorem atomReplay4947 : Numerics.SpanFeatureBounds (atomOwner ⟨4947,by decide⟩) (atomSpan ⟨4947,by decide⟩) (atomLeft ⟨4947,by decide⟩) (atomRight ⟨4947,by decide⟩) := by
  have hs : atomSpan ⟨4947,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4947,by decide⟩ = (⟨453294757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4947,by decide⟩ = (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4947_0_0j0
  · exact n4947_0_0j1
  · exact n4947_0_0j2
  · exact n4947_0_0j3
  · exact n4947_0_0j4
  · exact n4947_0_0j5
  · exact n4947_0_0j6
  · exact n4947_0_0j7
  · exact n4947_0_0j8
  · exact n4947_0_0j9
  · exact n4947_0_0j10
private theorem n4948_0_0j0 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t0
private theorem n4948_0_0j1 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t1
private theorem n4948_0_0j2 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t2
private theorem n4948_0_0j3 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t3
private theorem n4948_0_0j5 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t5
private theorem n4948_0_0j6 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4948_0_0v (fun _ => activeSpan128) n4948_0_0t6
private theorem n4948_0_0j7 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t7
private theorem n4948_0_0j8 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t8
private theorem n4948_0_0j9 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4948_0_0v (by simp) n4948_0_0t9
private theorem n4948_0_0j4 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4948_valid endpointValue4949_valid endpointPass4948_4
private theorem n4948_0_0j10 : SpanFeatureComponent (atomOwner ⟨4948,by decide⟩) 128 (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4948_valid endpointValue4949_valid endpointPass4948_10
theorem atomReplay4948 : Numerics.SpanFeatureBounds (atomOwner ⟨4948,by decide⟩) (atomSpan ⟨4948,by decide⟩) (atomLeft ⟨4948,by decide⟩) (atomRight ⟨4948,by decide⟩) := by
  have hs : atomSpan ⟨4948,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4948,by decide⟩ = (⟨1074486257,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4948,by decide⟩ = (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4948_0_0j0
  · exact n4948_0_0j1
  · exact n4948_0_0j2
  · exact n4948_0_0j3
  · exact n4948_0_0j4
  · exact n4948_0_0j5
  · exact n4948_0_0j6
  · exact n4948_0_0j7
  · exact n4948_0_0j8
  · exact n4948_0_0j9
  · exact n4948_0_0j10
private theorem n4949_0_0j0 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t0
private theorem n4949_0_0j1 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t1
private theorem n4949_0_0j2 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t2
private theorem n4949_0_0j3 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t3
private theorem n4949_0_0j5 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t5
private theorem n4949_0_0j6 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4949_0_0v (fun _ => activeSpan128) n4949_0_0t6
private theorem n4949_0_0j7 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t7
private theorem n4949_0_0j8 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t8
private theorem n4949_0_0j9 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4949_0_0v (by simp) n4949_0_0t9
private theorem n4949_0_0j4 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4949_valid endpointValue4950_valid endpointPass4949_4
private theorem n4949_0_0j10 : SpanFeatureComponent (atomOwner ⟨4949,by decide⟩) 128 (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4949_valid endpointValue4950_valid endpointPass4949_10
theorem atomReplay4949 : Numerics.SpanFeatureBounds (atomOwner ⟨4949,by decide⟩) (atomSpan ⟨4949,by decide⟩) (atomLeft ⟨4949,by decide⟩) (atomRight ⟨4949,by decide⟩) := by
  have hs : atomSpan ⟨4949,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4949,by decide⟩ = (⟨3626424361,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4949,by decide⟩ = (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4949_0_0j0
  · exact n4949_0_0j1
  · exact n4949_0_0j2
  · exact n4949_0_0j3
  · exact n4949_0_0j4
  · exact n4949_0_0j5
  · exact n4949_0_0j6
  · exact n4949_0_0j7
  · exact n4949_0_0j8
  · exact n4949_0_0j9
  · exact n4949_0_0j10
private theorem n4950_0_0j0 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t0
private theorem n4950_0_0j1 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t1
private theorem n4950_0_0j2 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t2
private theorem n4950_0_0j3 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t3
private theorem n4950_0_0j5 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t5
private theorem n4950_0_0j6 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4950_0_0v (fun _ => activeSpan128) n4950_0_0t6
private theorem n4950_0_0j7 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t7
private theorem n4950_0_0j8 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t8
private theorem n4950_0_0j9 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4950_0_0v (by simp) n4950_0_0t9
private theorem n4950_0_0j4 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4950_valid endpointValue4951_valid endpointPass4950_4
private theorem n4950_0_0j10 : SpanFeatureComponent (atomOwner ⟨4950,by decide⟩) 128 (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) (⟨262333,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4950_valid endpointValue4951_valid endpointPass4950_10
theorem atomReplay4950 : Numerics.SpanFeatureBounds (atomOwner ⟨4950,by decide⟩) (atomSpan ⟨4950,by decide⟩) (atomLeft ⟨4950,by decide⟩) (atomRight ⟨4950,by decide⟩) := by
  have hs : atomSpan ⟨4950,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4950,by decide⟩ = (⟨29011662289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4950,by decide⟩ = (⟨262333,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4950_0_0j0
  · exact n4950_0_0j1
  · exact n4950_0_0j2
  · exact n4950_0_0j3
  · exact n4950_0_0j4
  · exact n4950_0_0j5
  · exact n4950_0_0j6
  · exact n4950_0_0j7
  · exact n4950_0_0j8
  · exact n4950_0_0j9
  · exact n4950_0_0j10
private theorem n4951_0_0j0 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t0
private theorem n4951_0_0j1 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t1
private theorem n4951_0_0j2 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t2
private theorem n4951_0_0j3 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t3
private theorem n4951_0_0j5 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t5
private theorem n4951_0_0j6 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4951_0_0v (fun _ => activeSpan128) n4951_0_0t6
private theorem n4951_0_0j7 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t7
private theorem n4951_0_0j8 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t8
private theorem n4951_0_0j9 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4951_0_0v (by simp) n4951_0_0t9
private theorem n4951_0_0j4 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4951_valid endpointValue4952_valid endpointPass4951_4
private theorem n4951_0_0j10 : SpanFeatureComponent (atomOwner ⟨4951,by decide⟩) 128 (⟨262333,409600,by decide,by decide⟩ : ℚ) (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4951_valid endpointValue4952_valid endpointPass4951_10
theorem atomReplay4951 : Numerics.SpanFeatureBounds (atomOwner ⟨4951,by decide⟩) (atomSpan ⟨4951,by decide⟩) (atomLeft ⟨4951,by decide⟩) (atomRight ⟨4951,by decide⟩) := by
  have hs : atomSpan ⟨4951,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4951,by decide⟩ = (⟨262333,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4951,by decide⟩ = (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4951_0_0j0
  · exact n4951_0_0j1
  · exact n4951_0_0j2
  · exact n4951_0_0j3
  · exact n4951_0_0j4
  · exact n4951_0_0j5
  · exact n4951_0_0j6
  · exact n4951_0_0j7
  · exact n4951_0_0j8
  · exact n4951_0_0j9
  · exact n4951_0_0j10
private theorem n4952_0_0j0 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t0
private theorem n4952_0_0j1 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t1
private theorem n4952_0_0j2 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t2
private theorem n4952_0_0j3 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t3
private theorem n4952_0_0j5 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t5
private theorem n4952_0_0j6 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4952_0_0v (fun _ => activeSpan128) n4952_0_0t6
private theorem n4952_0_0j7 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t7
private theorem n4952_0_0j8 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t8
private theorem n4952_0_0j9 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4952_0_0v (by simp) n4952_0_0t9
private theorem n4952_0_0j4 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4952_valid endpointValue4953_valid endpointPass4952_4
private theorem n4952_0_0j10 : SpanFeatureComponent (atomOwner ⟨4952,by decide⟩) 128 (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4952_valid endpointValue4953_valid endpointPass4952_10
theorem atomReplay4952 : Numerics.SpanFeatureBounds (atomOwner ⟨4952,by decide⟩) (atomSpan ⟨4952,by decide⟩) (atomLeft ⟨4952,by decide⟩) (atomRight ⟨4952,by decide⟩) := by
  have hs : atomSpan ⟨4952,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4952,by decide⟩ = (⟨29012201423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4952,by decide⟩ = (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4952_0_0j0
  · exact n4952_0_0j1
  · exact n4952_0_0j2
  · exact n4952_0_0j3
  · exact n4952_0_0j4
  · exact n4952_0_0j5
  · exact n4952_0_0j6
  · exact n4952_0_0j7
  · exact n4952_0_0j8
  · exact n4952_0_0j9
  · exact n4952_0_0j10
private theorem n4953_0_0j0 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t0
private theorem n4953_0_0j1 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t1
private theorem n4953_0_0j2 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t2
private theorem n4953_0_0j3 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t3
private theorem n4953_0_0j5 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t5
private theorem n4953_0_0j6 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4953_0_0v (fun _ => activeSpan128) n4953_0_0t6
private theorem n4953_0_0j7 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t7
private theorem n4953_0_0j8 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t8
private theorem n4953_0_0j9 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4953_0_0v (by simp) n4953_0_0t9
private theorem n4953_0_0j4 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4953_valid endpointValue4954_valid endpointPass4953_4
private theorem n4953_0_0j10 : SpanFeatureComponent (atomOwner ⟨4953,by decide⟩) 128 (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4953_valid endpointValue4954_valid endpointPass4953_10
theorem atomReplay4953 : Numerics.SpanFeatureBounds (atomOwner ⟨4953,by decide⟩) (atomSpan ⟨4953,by decide⟩) (atomLeft ⟨4953,by decide⟩) (atomRight ⟨4953,by decide⟩) := by
  have hs : atomSpan ⟨4953,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4953,by decide⟩ = (⟨3626559143,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4953,by decide⟩ = (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4953_0_0j0
  · exact n4953_0_0j1
  · exact n4953_0_0j2
  · exact n4953_0_0j3
  · exact n4953_0_0j4
  · exact n4953_0_0j5
  · exact n4953_0_0j6
  · exact n4953_0_0j7
  · exact n4953_0_0j8
  · exact n4953_0_0j9
  · exact n4953_0_0j10
private theorem n4954_0_0j0 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t0
private theorem n4954_0_0j1 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t1
private theorem n4954_0_0j2 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t2
private theorem n4954_0_0j3 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t3
private theorem n4954_0_0j5 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t5
private theorem n4954_0_0j6 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4954_0_0v (fun _ => activeSpan128) n4954_0_0t6
private theorem n4954_0_0j7 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t7
private theorem n4954_0_0j8 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t8
private theorem n4954_0_0j9 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4954_0_0v (by simp) n4954_0_0t9
private theorem n4954_0_0j4 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4954_valid endpointValue4955_valid endpointPass4954_4
private theorem n4954_0_0j10 : SpanFeatureComponent (atomOwner ⟨4954,by decide⟩) 128 (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) (⟨453328451,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4954_valid endpointValue4955_valid endpointPass4954_10
theorem atomReplay4954 : Numerics.SpanFeatureBounds (atomOwner ⟨4954,by decide⟩) (atomSpan ⟨4954,by decide⟩) (atomLeft ⟨4954,by decide⟩) (atomRight ⟨4954,by decide⟩) := by
  have hs : atomSpan ⟨4954,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4954,by decide⟩ = (⟨1074546159,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4954,by decide⟩ = (⟨453328451,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4954_0_0j0
  · exact n4954_0_0j1
  · exact n4954_0_0j2
  · exact n4954_0_0j3
  · exact n4954_0_0j4
  · exact n4954_0_0j5
  · exact n4954_0_0j6
  · exact n4954_0_0j7
  · exact n4954_0_0j8
  · exact n4954_0_0j9
  · exact n4954_0_0j10
private theorem n4955_0_0j0 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t0
private theorem n4955_0_0j1 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t1
private theorem n4955_0_0j2 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t2
private theorem n4955_0_0j3 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t3
private theorem n4955_0_0j5 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t5
private theorem n4955_0_0j6 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4955_0_0v (fun _ => activeSpan128) n4955_0_0t6
private theorem n4955_0_0j7 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t7
private theorem n4955_0_0j8 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t8
private theorem n4955_0_0j9 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4955_0_0v (by simp) n4955_0_0t9
private theorem n4955_0_0j4 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4955_valid endpointValue4956_valid endpointPass4955_4
private theorem n4955_0_0j10 : SpanFeatureComponent (atomOwner ⟨4955,by decide⟩) 128 (⟨453328451,707788800,by decide,by decide⟩ : ℚ) (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4955_valid endpointValue4956_valid endpointPass4955_10
theorem atomReplay4955 : Numerics.SpanFeatureBounds (atomOwner ⟨4955,by decide⟩) (atomSpan ⟨4955,by decide⟩) (atomLeft ⟨4955,by decide⟩) (atomRight ⟨4955,by decide⟩) := by
  have hs : atomSpan ⟨4955,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4955,by decide⟩ = (⟨453328451,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4955,by decide⟩ = (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4955_0_0j0
  · exact n4955_0_0j1
  · exact n4955_0_0j2
  · exact n4955_0_0j3
  · exact n4955_0_0j4
  · exact n4955_0_0j5
  · exact n4955_0_0j6
  · exact n4955_0_0j7
  · exact n4955_0_0j8
  · exact n4955_0_0j9
  · exact n4955_0_0j10
private theorem n4956_0_0j0 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t0
private theorem n4956_0_0j1 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t1
private theorem n4956_0_0j2 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t2
private theorem n4956_0_0j3 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t3
private theorem n4956_0_0j5 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t5
private theorem n4956_0_0j6 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4956_0_0v (fun _ => activeSpan128) n4956_0_0t6
private theorem n4956_0_0j7 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t7
private theorem n4956_0_0j8 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t8
private theorem n4956_0_0j9 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4956_0_0v (by simp) n4956_0_0t9
private theorem n4956_0_0j4 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4956_valid endpointValue4957_valid endpointPass4956_4
private theorem n4956_0_0j10 : SpanFeatureComponent (atomOwner ⟨4956,by decide⟩) 128 (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) (⟨134322103,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4956_valid endpointValue4957_valid endpointPass4956_10
theorem atomReplay4956 : Numerics.SpanFeatureBounds (atomOwner ⟨4956,by decide⟩) (atomSpan ⟨4956,by decide⟩) (atomLeft ⟨4956,by decide⟩) (atomRight ⟨4956,by decide⟩) := by
  have hs : atomSpan ⟨4956,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4956,by decide⟩ = (⟨29013296851,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4956,by decide⟩ = (⟨134322103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4956_0_0j0
  · exact n4956_0_0j1
  · exact n4956_0_0j2
  · exact n4956_0_0j3
  · exact n4956_0_0j4
  · exact n4956_0_0j5
  · exact n4956_0_0j6
  · exact n4956_0_0j7
  · exact n4956_0_0j8
  · exact n4956_0_0j9
  · exact n4956_0_0j10
private theorem n4957_0_0j0 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t0
private theorem n4957_0_0j1 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t1
private theorem n4957_0_0j2 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t2
private theorem n4957_0_0j3 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t3
private theorem n4957_0_0j5 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t5
private theorem n4957_0_0j6 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4957_0_0v (fun _ => activeSpan128) n4957_0_0t6
private theorem n4957_0_0j7 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t7
private theorem n4957_0_0j8 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t8
private theorem n4957_0_0j9 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4957_0_0v (by simp) n4957_0_0t9
private theorem n4957_0_0j4 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4957_valid endpointValue4958_valid endpointPass4957_4
private theorem n4957_0_0j10 : SpanFeatureComponent (atomOwner ⟨4957,by decide⟩) 128 (⟨134322103,209715200,by decide,by decide⟩ : ℚ) (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4957_valid endpointValue4958_valid endpointPass4957_10
theorem atomReplay4957 : Numerics.SpanFeatureBounds (atomOwner ⟨4957,by decide⟩) (atomSpan ⟨4957,by decide⟩) (atomLeft ⟨4957,by decide⟩) (atomRight ⟨4957,by decide⟩) := by
  have hs : atomSpan ⟨4957,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4957,by decide⟩ = (⟨134322103,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4957,by decide⟩ = (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4957_0_0j0
  · exact n4957_0_0j1
  · exact n4957_0_0j2
  · exact n4957_0_0j3
  · exact n4957_0_0j4
  · exact n4957_0_0j5
  · exact n4957_0_0j6
  · exact n4957_0_0j7
  · exact n4957_0_0j8
  · exact n4957_0_0j9
  · exact n4957_0_0j10
private theorem n4958_0_0j0 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t0
private theorem n4958_0_0j1 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t1
private theorem n4958_0_0j2 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t2
private theorem n4958_0_0j3 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t3
private theorem n4958_0_0j5 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t5
private theorem n4958_0_0j6 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4958_0_0v (fun _ => activeSpan128) n4958_0_0t6
private theorem n4958_0_0j7 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t7
private theorem n4958_0_0j8 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t8
private theorem n4958_0_0j9 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4958_0_0v (by simp) n4958_0_0t9
private theorem n4958_0_0j4 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4958_valid endpointValue4959_valid endpointPass4958_4
private theorem n4958_0_0j10 : SpanFeatureComponent (atomOwner ⟨4958,by decide⟩) 128 (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) (⟨56668229,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4958_valid endpointValue4959_valid endpointPass4958_10
theorem atomReplay4958 : Numerics.SpanFeatureBounds (atomOwner ⟨4958,by decide⟩) (atomSpan ⟨4958,by decide⟩) (atomLeft ⟨4958,by decide⟩) (atomRight ⟨4958,by decide⟩) := by
  have hs : atomSpan ⟨4958,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4958,by decide⟩ = (⟨29013853049,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4958,by decide⟩ = (⟨56668229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4958_0_0j0
  · exact n4958_0_0j1
  · exact n4958_0_0j2
  · exact n4958_0_0j3
  · exact n4958_0_0j4
  · exact n4958_0_0j5
  · exact n4958_0_0j6
  · exact n4958_0_0j7
  · exact n4958_0_0j8
  · exact n4958_0_0j9
  · exact n4958_0_0j10
private theorem n4959_0_0j0 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t0
private theorem n4959_0_0j1 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t1
private theorem n4959_0_0j2 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t2
private theorem n4959_0_0j3 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t3
private theorem n4959_0_0j5 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t5
private theorem n4959_0_0j6 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n4959_0_0v (fun _ => activeSpan128) n4959_0_0t6
private theorem n4959_0_0j7 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t7
private theorem n4959_0_0j8 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t8
private theorem n4959_0_0j9 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4959_0_0v (by simp) n4959_0_0t9
private theorem n4959_0_0j4 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4959_valid endpointValue4960_valid endpointPass4959_4
private theorem n4959_0_0j10 : SpanFeatureComponent (atomOwner ⟨4959,by decide⟩) 128 (⟨56668229,88473600,by decide,by decide⟩ : ℚ) (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4959_valid endpointValue4960_valid endpointPass4959_10
theorem atomReplay4959 : Numerics.SpanFeatureBounds (atomOwner ⟨4959,by decide⟩) (atomSpan ⟨4959,by decide⟩) (atomLeft ⟨4959,by decide⟩) (atomRight ⟨4959,by decide⟩) := by
  have hs : atomSpan ⟨4959,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨4959,by decide⟩ = (⟨56668229,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4959,by decide⟩ = (⟨1074607957,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4959_0_0j0
  · exact n4959_0_0j1
  · exact n4959_0_0j2
  · exact n4959_0_0j3
  · exact n4959_0_0j4
  · exact n4959_0_0j5
  · exact n4959_0_0j6
  · exact n4959_0_0j7
  · exact n4959_0_0j8
  · exact n4959_0_0j9
  · exact n4959_0_0j10

theorem replayPart154 : CoversIndices AtomReplayed 4928 4960 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4928 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4928
  · intro h
    exact atomReplay4929
  · intro h
    exact atomReplay4930
  · intro h
    exact atomReplay4931
  · intro h
    exact atomReplay4932
  · intro h
    exact atomReplay4933
  · intro h
    exact atomReplay4934
  · intro h
    exact atomReplay4935
  · intro h
    exact atomReplay4936
  · intro h
    exact atomReplay4937
  · intro h
    exact atomReplay4938
  · intro h
    exact atomReplay4939
  · intro h
    exact atomReplay4940
  · intro h
    exact atomReplay4941
  · intro h
    exact atomReplay4942
  · intro h
    exact atomReplay4943
  · intro h
    exact atomReplay4944
  · intro h
    exact atomReplay4945
  · intro h
    exact atomReplay4946
  · intro h
    exact atomReplay4947
  · intro h
    exact atomReplay4948
  · intro h
    exact atomReplay4949
  · intro h
    exact atomReplay4950
  · intro h
    exact atomReplay4951
  · intro h
    exact atomReplay4952
  · intro h
    exact atomReplay4953
  · intro h
    exact atomReplay4954
  · intro h
    exact atomReplay4955
  · intro h
    exact atomReplay4956
  · intro h
    exact atomReplay4957
  · intro h
    exact atomReplay4958
  · intro h
    exact atomReplay4959
end Frankl.CertificateFeature
