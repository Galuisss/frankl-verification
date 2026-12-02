import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part163
import Frankl.CertificateFeatureReplay.Part161
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5216_0_0j0 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t0
private theorem n5216_0_0j1 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t1
private theorem n5216_0_0j2 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t2
private theorem n5216_0_0j3 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t3
private theorem n5216_0_0j5 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t5
private theorem n5216_0_0j6 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5216_0_0v (fun _ => activeSpan128) n5216_0_0t6
private theorem n5216_0_0j7 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t7
private theorem n5216_0_0j8 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t8
private theorem n5216_0_0j9 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5216_0_0v (by simp) n5216_0_0t9
private theorem n5216_0_0j4 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5216_valid endpointValue5217_valid endpointPass5216_4
private theorem n5216_0_0j10 : SpanFeatureComponent (atomOwner ⟨5216,by decide⟩) 128 (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5216_valid endpointValue5217_valid endpointPass5216_10
theorem atomReplay5216 : Numerics.SpanFeatureBounds (atomOwner ⟨5216,by decide⟩) (atomSpan ⟨5216,by decide⟩) (atomLeft ⟨5216,by decide⟩) (atomRight ⟨5216,by decide⟩) := by
  have hs : atomSpan ⟨5216,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5216,by decide⟩ = (⟨29115319031,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5216,by decide⟩ = (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5216_0_0j0
  · exact n5216_0_0j1
  · exact n5216_0_0j2
  · exact n5216_0_0j3
  · exact n5216_0_0j4
  · exact n5216_0_0j5
  · exact n5216_0_0j6
  · exact n5216_0_0j7
  · exact n5216_0_0j8
  · exact n5216_0_0j9
  · exact n5216_0_0j10
private theorem n5217_0_0j0 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t0
private theorem n5217_0_0j1 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t1
private theorem n5217_0_0j2 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t2
private theorem n5217_0_0j3 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t3
private theorem n5217_0_0j5 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t5
private theorem n5217_0_0j6 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5217_0_0v (fun _ => activeSpan128) n5217_0_0t6
private theorem n5217_0_0j7 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t7
private theorem n5217_0_0j8 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t8
private theorem n5217_0_0j9 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5217_0_0v (by simp) n5217_0_0t9
private theorem n5217_0_0j4 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5217_valid endpointValue5218_valid endpointPass5217_4
private theorem n5217_0_0j10 : SpanFeatureComponent (atomOwner ⟨5217,by decide⟩) 128 (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5217_valid endpointValue5218_valid endpointPass5217_10
theorem atomReplay5217 : Numerics.SpanFeatureBounds (atomOwner ⟨5217,by decide⟩) (atomSpan ⟨5217,by decide⟩) (atomLeft ⟨5217,by decide⟩) (atomRight ⟨5217,by decide⟩) := by
  have hs : atomSpan ⟨5217,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5217,by decide⟩ = (⟨3639469931,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5217,by decide⟩ = (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5217_0_0j0
  · exact n5217_0_0j1
  · exact n5217_0_0j2
  · exact n5217_0_0j3
  · exact n5217_0_0j4
  · exact n5217_0_0j5
  · exact n5217_0_0j6
  · exact n5217_0_0j7
  · exact n5217_0_0j8
  · exact n5217_0_0j9
  · exact n5217_0_0j10
private theorem n5218_0_0j0 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t0
private theorem n5218_0_0j1 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t1
private theorem n5218_0_0j2 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t2
private theorem n5218_0_0j3 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t3
private theorem n5218_0_0j5 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t5
private theorem n5218_0_0j6 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5218_0_0v (fun _ => activeSpan128) n5218_0_0t6
private theorem n5218_0_0j7 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t7
private theorem n5218_0_0j8 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t8
private theorem n5218_0_0j9 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5218_0_0v (by simp) n5218_0_0t9
private theorem n5218_0_0j4 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5218_valid endpointValue5219_valid endpointPass5218_4
private theorem n5218_0_0j10 : SpanFeatureComponent (atomOwner ⟨5218,by decide⟩) 128 (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) (⟨454947497,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5218_valid endpointValue5219_valid endpointPass5218_10
theorem atomReplay5218 : Numerics.SpanFeatureBounds (atomOwner ⟨5218,by decide⟩) (atomSpan ⟨5218,by decide⟩) (atomLeft ⟨5218,by decide⟩) (atomRight ⟨5218,by decide⟩) := by
  have hs : atomSpan ⟨5218,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5218,by decide⟩ = (⟨1078377767,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5218,by decide⟩ = (⟨454947497,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5218_0_0j0
  · exact n5218_0_0j1
  · exact n5218_0_0j2
  · exact n5218_0_0j3
  · exact n5218_0_0j4
  · exact n5218_0_0j5
  · exact n5218_0_0j6
  · exact n5218_0_0j7
  · exact n5218_0_0j8
  · exact n5218_0_0j9
  · exact n5218_0_0j10
private theorem n5219_0_0j0 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t0
private theorem n5219_0_0j1 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t1
private theorem n5219_0_0j2 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t2
private theorem n5219_0_0j3 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t3
private theorem n5219_0_0j5 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t5
private theorem n5219_0_0j6 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5219_0_0v (fun _ => activeSpan128) n5219_0_0t6
private theorem n5219_0_0j7 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t7
private theorem n5219_0_0j8 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t8
private theorem n5219_0_0j9 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5219_0_0v (by simp) n5219_0_0t9
private theorem n5219_0_0j4 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5219_valid endpointValue5220_valid endpointPass5219_4
private theorem n5219_0_0j10 : SpanFeatureComponent (atomOwner ⟨5219,by decide⟩) 128 (⟨454947497,707788800,by decide,by decide⟩ : ℚ) (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5219_valid endpointValue5220_valid endpointPass5219_10
theorem atomReplay5219 : Numerics.SpanFeatureBounds (atomOwner ⟨5219,by decide⟩) (atomSpan ⟨5219,by decide⟩) (atomLeft ⟨5219,by decide⟩) (atomRight ⟨5219,by decide⟩) := by
  have hs : atomSpan ⟨5219,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5219,by decide⟩ = (⟨454947497,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5219,by decide⟩ = (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5219_0_0j0
  · exact n5219_0_0j1
  · exact n5219_0_0j2
  · exact n5219_0_0j3
  · exact n5219_0_0j4
  · exact n5219_0_0j5
  · exact n5219_0_0j6
  · exact n5219_0_0j7
  · exact n5219_0_0j8
  · exact n5219_0_0j9
  · exact n5219_0_0j10
private theorem n5220_0_0j0 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t0
private theorem n5220_0_0j1 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t1
private theorem n5220_0_0j2 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t2
private theorem n5220_0_0j3 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t3
private theorem n5220_0_0j5 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t5
private theorem n5220_0_0j6 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5220_0_0v (fun _ => activeSpan128) n5220_0_0t6
private theorem n5220_0_0j7 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t7
private theorem n5220_0_0j8 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t8
private theorem n5220_0_0j9 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5220_0_0v (by simp) n5220_0_0t9
private theorem n5220_0_0j4 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5220_valid endpointValue5221_valid endpointPass5220_4
private theorem n5220_0_0j10 : SpanFeatureComponent (atomOwner ⟨5220,by decide⟩) 128 (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) (⟨134803331,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5220_valid endpointValue5221_valid endpointPass5220_10
theorem atomReplay5220 : Numerics.SpanFeatureBounds (atomOwner ⟨5220,by decide⟩) (atomSpan ⟨5220,by decide⟩) (atomLeft ⟨5220,by decide⟩) (atomRight ⟨5220,by decide⟩) := by
  have hs : atomSpan ⟨5220,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5220,by decide⟩ = (⟨29117079739,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5220,by decide⟩ = (⟨134803331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5220_0_0j0
  · exact n5220_0_0j1
  · exact n5220_0_0j2
  · exact n5220_0_0j3
  · exact n5220_0_0j4
  · exact n5220_0_0j5
  · exact n5220_0_0j6
  · exact n5220_0_0j7
  · exact n5220_0_0j8
  · exact n5220_0_0j9
  · exact n5220_0_0j10
private theorem n5221_0_0j0 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t0
private theorem n5221_0_0j1 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t1
private theorem n5221_0_0j2 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t2
private theorem n5221_0_0j3 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t3
private theorem n5221_0_0j5 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t5
private theorem n5221_0_0j6 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5221_0_0v (fun _ => activeSpan128) n5221_0_0t6
private theorem n5221_0_0j7 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t7
private theorem n5221_0_0j8 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t8
private theorem n5221_0_0j9 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5221_0_0v (by simp) n5221_0_0t9
private theorem n5221_0_0j4 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5221_valid endpointValue5222_valid endpointPass5221_4
private theorem n5221_0_0j10 : SpanFeatureComponent (atomOwner ⟨5221,by decide⟩) 128 (⟨134803331,209715200,by decide,by decide⟩ : ℚ) (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5221_valid endpointValue5222_valid endpointPass5221_10
theorem atomReplay5221 : Numerics.SpanFeatureBounds (atomOwner ⟨5221,by decide⟩) (atomSpan ⟨5221,by decide⟩) (atomLeft ⟨5221,by decide⟩) (atomRight ⟨5221,by decide⟩) := by
  have hs : atomSpan ⟨5221,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5221,by decide⟩ = (⟨134803331,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5221,by decide⟩ = (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5221_0_0j0
  · exact n5221_0_0j1
  · exact n5221_0_0j2
  · exact n5221_0_0j3
  · exact n5221_0_0j4
  · exact n5221_0_0j5
  · exact n5221_0_0j6
  · exact n5221_0_0j7
  · exact n5221_0_0j8
  · exact n5221_0_0j9
  · exact n5221_0_0j10
private theorem n5222_0_0j0 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t0
private theorem n5222_0_0j1 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t1
private theorem n5222_0_0j2 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t2
private theorem n5222_0_0j3 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t3
private theorem n5222_0_0j5 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t5
private theorem n5222_0_0j6 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5222_0_0v (fun _ => activeSpan128) n5222_0_0t6
private theorem n5222_0_0j7 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t7
private theorem n5222_0_0j8 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t8
private theorem n5222_0_0j9 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5222_0_0v (by simp) n5222_0_0t9
private theorem n5222_0_0j4 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5222_valid endpointValue5223_valid endpointPass5222_4
private theorem n5222_0_0j10 : SpanFeatureComponent (atomOwner ⟨5222,by decide⟩) 128 (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) (⟨888623,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5222_valid endpointValue5223_valid endpointPass5222_10
theorem atomReplay5222 : Numerics.SpanFeatureBounds (atomOwner ⟨5222,by decide⟩) (atomSpan ⟨5222,by decide⟩) (atomLeft ⟨5222,by decide⟩) (atomRight ⟨5222,by decide⟩) := by
  have hs : atomSpan ⟨5222,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5222,by decide⟩ = (⟨29117959073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5222,by decide⟩ = (⟨888623,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5222_0_0j0
  · exact n5222_0_0j1
  · exact n5222_0_0j2
  · exact n5222_0_0j3
  · exact n5222_0_0j4
  · exact n5222_0_0j5
  · exact n5222_0_0j6
  · exact n5222_0_0j7
  · exact n5222_0_0j8
  · exact n5222_0_0j9
  · exact n5222_0_0j10
private theorem n5223_0_0j0 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t0
private theorem n5223_0_0j1 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t1
private theorem n5223_0_0j2 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t2
private theorem n5223_0_0j3 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t3
private theorem n5223_0_0j5 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t5
private theorem n5223_0_0j6 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5223_0_0v (fun _ => activeSpan128) n5223_0_0t6
private theorem n5223_0_0j7 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t7
private theorem n5223_0_0j8 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t8
private theorem n5223_0_0j9 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5223_0_0v (by simp) n5223_0_0t9
private theorem n5223_0_0j4 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5223_valid endpointValue5224_valid endpointPass5223_4
private theorem n5223_0_0j10 : SpanFeatureComponent (atomOwner ⟨5223,by decide⟩) 128 (⟨888623,1382400,by decide,by decide⟩ : ℚ) (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5223_valid endpointValue5224_valid endpointPass5223_10
theorem atomReplay5223 : Numerics.SpanFeatureBounds (atomOwner ⟨5223,by decide⟩) (atomSpan ⟨5223,by decide⟩) (atomLeft ⟨5223,by decide⟩) (atomRight ⟨5223,by decide⟩) := by
  have hs : atomSpan ⟨5223,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5223,by decide⟩ = (⟨888623,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5223,by decide⟩ = (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5223_0_0j0
  · exact n5223_0_0j1
  · exact n5223_0_0j2
  · exact n5223_0_0j3
  · exact n5223_0_0j4
  · exact n5223_0_0j5
  · exact n5223_0_0j6
  · exact n5223_0_0j7
  · exact n5223_0_0j8
  · exact n5223_0_0j9
  · exact n5223_0_0j10
private theorem n5224_0_0j0 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t0
private theorem n5224_0_0j1 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t1
private theorem n5224_0_0j2 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t2
private theorem n5224_0_0j3 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t3
private theorem n5224_0_0j5 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t5
private theorem n5224_0_0j6 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5224_0_0v (fun _ => activeSpan128) n5224_0_0t6
private theorem n5224_0_0j7 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t7
private theorem n5224_0_0j8 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t8
private theorem n5224_0_0j9 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5224_0_0v (by simp) n5224_0_0t9
private theorem n5224_0_0j4 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5224_valid endpointValue5225_valid endpointPass5224_4
private theorem n5224_0_0j10 : SpanFeatureComponent (atomOwner ⟨5224,by decide⟩) 128 (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5224_valid endpointValue5225_valid endpointPass5224_10
theorem atomReplay5224 : Numerics.SpanFeatureBounds (atomOwner ⟨5224,by decide⟩) (atomSpan ⟨5224,by decide⟩) (atomLeft ⟨5224,by decide⟩) (atomRight ⟨5224,by decide⟩) := by
  have hs : atomSpan ⟨5224,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5224,by decide⟩ = (⟨1078475469,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5224,by decide⟩ = (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5224_0_0j0
  · exact n5224_0_0j1
  · exact n5224_0_0j2
  · exact n5224_0_0j3
  · exact n5224_0_0j4
  · exact n5224_0_0j5
  · exact n5224_0_0j6
  · exact n5224_0_0j7
  · exact n5224_0_0j8
  · exact n5224_0_0j9
  · exact n5224_0_0j10
private theorem n5225_0_0j0 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t0
private theorem n5225_0_0j1 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t1
private theorem n5225_0_0j2 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t2
private theorem n5225_0_0j3 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t3
private theorem n5225_0_0j5 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t5
private theorem n5225_0_0j6 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5225_0_0v (fun _ => activeSpan128) n5225_0_0t6
private theorem n5225_0_0j7 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t7
private theorem n5225_0_0j8 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t8
private theorem n5225_0_0j9 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5225_0_0v (by simp) n5225_0_0t9
private theorem n5225_0_0j4 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5225_valid endpointValue5226_valid endpointPass5225_4
private theorem n5225_0_0j10 : SpanFeatureComponent (atomOwner ⟨5225,by decide⟩) 128 (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5225_valid endpointValue5226_valid endpointPass5225_10
theorem atomReplay5225 : Numerics.SpanFeatureBounds (atomOwner ⟨5225,by decide⟩) (atomSpan ⟨5225,by decide⟩) (atomLeft ⟨5225,by decide⟩) (atomRight ⟨5225,by decide⟩) := by
  have hs : atomSpan ⟨5225,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5225,by decide⟩ = (⟨3639909583,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5225,by decide⟩ = (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5225_0_0j0
  · exact n5225_0_0j1
  · exact n5225_0_0j2
  · exact n5225_0_0j3
  · exact n5225_0_0j4
  · exact n5225_0_0j5
  · exact n5225_0_0j6
  · exact n5225_0_0j7
  · exact n5225_0_0j8
  · exact n5225_0_0j9
  · exact n5225_0_0j10
private theorem n5226_0_0j0 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t0
private theorem n5226_0_0j1 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t1
private theorem n5226_0_0j2 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t2
private theorem n5226_0_0j3 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t3
private theorem n5226_0_0j5 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t5
private theorem n5226_0_0j6 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5226_0_0v (fun _ => activeSpan128) n5226_0_0t6
private theorem n5226_0_0j7 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t7
private theorem n5226_0_0j8 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t8
private theorem n5226_0_0j9 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5226_0_0v (by simp) n5226_0_0t9
private theorem n5226_0_0j4 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5226_valid endpointValue5227_valid endpointPass5226_4
private theorem n5226_0_0j10 : SpanFeatureComponent (atomOwner ⟨5226,by decide⟩) 128 (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) (⟨16851941,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5226_valid endpointValue5227_valid endpointPass5226_10
theorem atomReplay5226 : Numerics.SpanFeatureBounds (atomOwner ⟨5226,by decide⟩) (atomSpan ⟨5226,by decide⟩) (atomLeft ⟨5226,by decide⟩) (atomRight ⟨5226,by decide⟩) := by
  have hs : atomSpan ⟨5226,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5226,by decide⟩ = (⟨29119715461,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5226,by decide⟩ = (⟨16851941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5226_0_0j0
  · exact n5226_0_0j1
  · exact n5226_0_0j2
  · exact n5226_0_0j3
  · exact n5226_0_0j4
  · exact n5226_0_0j5
  · exact n5226_0_0j6
  · exact n5226_0_0j7
  · exact n5226_0_0j8
  · exact n5226_0_0j9
  · exact n5226_0_0j10
private theorem n5227_0_0j0 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t0
private theorem n5227_0_0j1 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t1
private theorem n5227_0_0j2 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t2
private theorem n5227_0_0j3 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t3
private theorem n5227_0_0j5 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t5
private theorem n5227_0_0j6 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5227_0_0v (fun _ => activeSpan128) n5227_0_0t6
private theorem n5227_0_0j7 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t7
private theorem n5227_0_0j8 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t8
private theorem n5227_0_0j9 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5227_0_0v (by simp) n5227_0_0t9
private theorem n5227_0_0j4 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5227_valid endpointValue5228_valid endpointPass5227_4
private theorem n5227_0_0j10 : SpanFeatureComponent (atomOwner ⟨5227,by decide⟩) 128 (⟨16851941,26214400,by decide,by decide⟩ : ℚ) (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5227_valid endpointValue5228_valid endpointPass5227_10
theorem atomReplay5227 : Numerics.SpanFeatureBounds (atomOwner ⟨5227,by decide⟩) (atomSpan ⟨5227,by decide⟩) (atomLeft ⟨5227,by decide⟩) (atomRight ⟨5227,by decide⟩) := by
  have hs : atomSpan ⟨5227,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5227,by decide⟩ = (⟨16851941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5227,by decide⟩ = (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5227_0_0j0
  · exact n5227_0_0j1
  · exact n5227_0_0j2
  · exact n5227_0_0j3
  · exact n5227_0_0j4
  · exact n5227_0_0j5
  · exact n5227_0_0j6
  · exact n5227_0_0j7
  · exact n5227_0_0j8
  · exact n5227_0_0j9
  · exact n5227_0_0j10
private theorem n5228_0_0j0 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t0
private theorem n5228_0_0j1 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t1
private theorem n5228_0_0j2 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t2
private theorem n5228_0_0j3 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t3
private theorem n5228_0_0j5 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t5
private theorem n5228_0_0j6 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5228_0_0v (fun _ => activeSpan128) n5228_0_0t6
private theorem n5228_0_0j7 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t7
private theorem n5228_0_0j8 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t8
private theorem n5228_0_0j9 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5228_0_0v (by simp) n5228_0_0t9
private theorem n5228_0_0j4 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5228_valid endpointValue5229_valid endpointPass5228_4
private theorem n5228_0_0j10 : SpanFeatureComponent (atomOwner ⟨5228,by decide⟩) 128 (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5228_valid endpointValue5229_valid endpointPass5228_10
theorem atomReplay5228 : Numerics.SpanFeatureBounds (atomOwner ⟨5228,by decide⟩) (atomSpan ⟨5228,by decide⟩) (atomLeft ⟨5228,by decide⟩) (atomRight ⟨5228,by decide⟩) := by
  have hs : atomSpan ⟨5228,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5228,by decide⟩ = (⟨29120592419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5228,by decide⟩ = (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5228_0_0j0
  · exact n5228_0_0j1
  · exact n5228_0_0j2
  · exact n5228_0_0j3
  · exact n5228_0_0j4
  · exact n5228_0_0j5
  · exact n5228_0_0j6
  · exact n5228_0_0j7
  · exact n5228_0_0j8
  · exact n5228_0_0j9
  · exact n5228_0_0j10
private theorem n5229_0_0j0 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t0
private theorem n5229_0_0j1 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t1
private theorem n5229_0_0j2 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t2
private theorem n5229_0_0j3 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t3
private theorem n5229_0_0j5 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t5
private theorem n5229_0_0j6 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5229_0_0v (fun _ => activeSpan128) n5229_0_0t6
private theorem n5229_0_0j7 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t7
private theorem n5229_0_0j8 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t8
private theorem n5229_0_0j9 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5229_0_0v (by simp) n5229_0_0t9
private theorem n5229_0_0j4 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5229_valid endpointValue5230_valid endpointPass5229_4
private theorem n5229_0_0j10 : SpanFeatureComponent (atomOwner ⟨5229,by decide⟩) 128 (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5229_valid endpointValue5230_valid endpointPass5229_10
theorem atomReplay5229 : Numerics.SpanFeatureBounds (atomOwner ⟨5229,by decide⟩) (atomSpan ⟨5229,by decide⟩) (atomLeft ⟨5229,by decide⟩) (atomRight ⟨5229,by decide⟩) := by
  have hs : atomSpan ⟨5229,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5229,by decide⟩ = (⟨3640128821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5229,by decide⟩ = (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5229_0_0j0
  · exact n5229_0_0j1
  · exact n5229_0_0j2
  · exact n5229_0_0j3
  · exact n5229_0_0j4
  · exact n5229_0_0j5
  · exact n5229_0_0j6
  · exact n5229_0_0j7
  · exact n5229_0_0j8
  · exact n5229_0_0j9
  · exact n5229_0_0j10
private theorem n5230_0_0j0 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t0
private theorem n5230_0_0j1 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t1
private theorem n5230_0_0j2 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t2
private theorem n5230_0_0j3 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t3
private theorem n5230_0_0j5 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t5
private theorem n5230_0_0j6 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5230_0_0v (fun _ => activeSpan128) n5230_0_0t6
private theorem n5230_0_0j7 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t7
private theorem n5230_0_0j8 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t8
private theorem n5230_0_0j9 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5230_0_0v (by simp) n5230_0_0t9
private theorem n5230_0_0j4 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5230_valid endpointValue5231_valid endpointPass5230_4
private theorem n5230_0_0j10 : SpanFeatureComponent (atomOwner ⟨5230,by decide⟩) 128 (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) (⟨56878723,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5230_valid endpointValue5231_valid endpointPass5230_10
theorem atomReplay5230 : Numerics.SpanFeatureBounds (atomOwner ⟨5230,by decide⟩) (atomSpan ⟨5230,by decide⟩) (atomLeft ⟨5230,by decide⟩) (atomRight ⟨5230,by decide⟩) := by
  have hs : atomSpan ⟨5230,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5230,by decide⟩ = (⟨1078572907,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5230,by decide⟩ = (⟨56878723,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5230_0_0j0
  · exact n5230_0_0j1
  · exact n5230_0_0j2
  · exact n5230_0_0j3
  · exact n5230_0_0j4
  · exact n5230_0_0j5
  · exact n5230_0_0j6
  · exact n5230_0_0j7
  · exact n5230_0_0j8
  · exact n5230_0_0j9
  · exact n5230_0_0j10
private theorem n5231_0_0j0 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t0
private theorem n5231_0_0j1 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t1
private theorem n5231_0_0j2 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t2
private theorem n5231_0_0j3 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t3
private theorem n5231_0_0j5 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t5
private theorem n5231_0_0j6 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5231_0_0v (fun _ => activeSpan128) n5231_0_0t6
private theorem n5231_0_0j7 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t7
private theorem n5231_0_0j8 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t8
private theorem n5231_0_0j9 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5231_0_0v (by simp) n5231_0_0t9
private theorem n5231_0_0j4 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5231_valid endpointValue5232_valid endpointPass5231_4
private theorem n5231_0_0j10 : SpanFeatureComponent (atomOwner ⟨5231,by decide⟩) 128 (⟨56878723,88473600,by decide,by decide⟩ : ℚ) (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5231_valid endpointValue5232_valid endpointPass5231_10
theorem atomReplay5231 : Numerics.SpanFeatureBounds (atomOwner ⟨5231,by decide⟩) (atomSpan ⟨5231,by decide⟩) (atomLeft ⟨5231,by decide⟩) (atomRight ⟨5231,by decide⟩) := by
  have hs : atomSpan ⟨5231,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5231,by decide⟩ = (⟨56878723,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5231,by decide⟩ = (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5231_0_0j0
  · exact n5231_0_0j1
  · exact n5231_0_0j2
  · exact n5231_0_0j3
  · exact n5231_0_0j4
  · exact n5231_0_0j5
  · exact n5231_0_0j6
  · exact n5231_0_0j7
  · exact n5231_0_0j8
  · exact n5231_0_0j9
  · exact n5231_0_0j10
private theorem n5232_0_0j0 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t0
private theorem n5232_0_0j1 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t1
private theorem n5232_0_0j2 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t2
private theorem n5232_0_0j3 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t3
private theorem n5232_0_0j5 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t5
private theorem n5232_0_0j6 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5232_0_0v (fun _ => activeSpan128) n5232_0_0t6
private theorem n5232_0_0j7 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t7
private theorem n5232_0_0j8 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t8
private theorem n5232_0_0j9 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5232_0_0v (by simp) n5232_0_0t9
private theorem n5232_0_0j4 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5232_valid endpointValue5233_valid endpointPass5232_4
private theorem n5232_0_0j10 : SpanFeatureComponent (atomOwner ⟨5232,by decide⟩) 128 (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) (⟨134827689,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5232_valid endpointValue5233_valid endpointPass5232_10
theorem atomReplay5232 : Numerics.SpanFeatureBounds (atomOwner ⟨5232,by decide⟩) (atomSpan ⟨5232,by decide⟩) (atomLeft ⟨5232,by decide⟩) (atomRight ⟨5232,by decide⟩) := by
  have hs : atomSpan ⟨5232,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5232,by decide⟩ = (⟨29122343623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5232,by decide⟩ = (⟨134827689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5232_0_0j0
  · exact n5232_0_0j1
  · exact n5232_0_0j2
  · exact n5232_0_0j3
  · exact n5232_0_0j4
  · exact n5232_0_0j5
  · exact n5232_0_0j6
  · exact n5232_0_0j7
  · exact n5232_0_0j8
  · exact n5232_0_0j9
  · exact n5232_0_0j10
private theorem n5233_0_0j0 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t0
private theorem n5233_0_0j1 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t1
private theorem n5233_0_0j2 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t2
private theorem n5233_0_0j3 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t3
private theorem n5233_0_0j5 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t5
private theorem n5233_0_0j6 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5233_0_0v (fun _ => activeSpan128) n5233_0_0t6
private theorem n5233_0_0j7 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t7
private theorem n5233_0_0j8 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t8
private theorem n5233_0_0j9 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5233_0_0v (by simp) n5233_0_0t9
private theorem n5233_0_0j4 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5233_valid endpointValue5234_valid endpointPass5233_4
private theorem n5233_0_0j10 : SpanFeatureComponent (atomOwner ⟨5233,by decide⟩) 128 (⟨134827689,209715200,by decide,by decide⟩ : ℚ) (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5233_valid endpointValue5234_valid endpointPass5233_10
theorem atomReplay5233 : Numerics.SpanFeatureBounds (atomOwner ⟨5233,by decide⟩) (atomSpan ⟨5233,by decide⟩) (atomLeft ⟨5233,by decide⟩) (atomRight ⟨5233,by decide⟩) := by
  have hs : atomSpan ⟨5233,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5233,by decide⟩ = (⟨134827689,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5233,by decide⟩ = (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5233_0_0j0
  · exact n5233_0_0j1
  · exact n5233_0_0j2
  · exact n5233_0_0j3
  · exact n5233_0_0j4
  · exact n5233_0_0j5
  · exact n5233_0_0j6
  · exact n5233_0_0j7
  · exact n5233_0_0j8
  · exact n5233_0_0j9
  · exact n5233_0_0j10
private theorem n5234_0_0j0 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t0
private theorem n5234_0_0j1 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t1
private theorem n5234_0_0j2 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t2
private theorem n5234_0_0j3 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t3
private theorem n5234_0_0j5 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t5
private theorem n5234_0_0j6 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5234_0_0v (fun _ => activeSpan128) n5234_0_0t6
private theorem n5234_0_0j7 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t7
private theorem n5234_0_0j8 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t8
private theorem n5234_0_0j9 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5234_0_0v (by simp) n5234_0_0t9
private theorem n5234_0_0j4 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5234_valid endpointValue5235_valid endpointPass5234_4
private theorem n5234_0_0j10 : SpanFeatureComponent (atomOwner ⟨5234,by decide⟩) 128 (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) (⟨455057101,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5234_valid endpointValue5235_valid endpointPass5234_10
theorem atomReplay5234 : Numerics.SpanFeatureBounds (atomOwner ⟨5234,by decide⟩) (atomSpan ⟨5234,by decide⟩) (atomLeft ⟨5234,by decide⟩) (atomRight ⟨5234,by decide⟩) := by
  have hs : atomSpan ⟨5234,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5234,by decide⟩ = (⟨29123217773,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5234,by decide⟩ = (⟨455057101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5234_0_0j0
  · exact n5234_0_0j1
  · exact n5234_0_0j2
  · exact n5234_0_0j3
  · exact n5234_0_0j4
  · exact n5234_0_0j5
  · exact n5234_0_0j6
  · exact n5234_0_0j7
  · exact n5234_0_0j8
  · exact n5234_0_0j9
  · exact n5234_0_0j10
private theorem n5235_0_0j0 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t0
private theorem n5235_0_0j1 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t1
private theorem n5235_0_0j2 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t2
private theorem n5235_0_0j3 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t3
private theorem n5235_0_0j5 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t5
private theorem n5235_0_0j6 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5235_0_0v (fun _ => activeSpan128) n5235_0_0t6
private theorem n5235_0_0j7 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t7
private theorem n5235_0_0j8 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t8
private theorem n5235_0_0j9 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5235_0_0v (by simp) n5235_0_0t9
private theorem n5235_0_0j4 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5235_valid endpointValue5236_valid endpointPass5235_4
private theorem n5235_0_0j10 : SpanFeatureComponent (atomOwner ⟨5235,by decide⟩) 128 (⟨455057101,707788800,by decide,by decide⟩ : ℚ) (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5235_valid endpointValue5236_valid endpointPass5235_10
theorem atomReplay5235 : Numerics.SpanFeatureBounds (atomOwner ⟨5235,by decide⟩) (atomSpan ⟨5235,by decide⟩) (atomLeft ⟨5235,by decide⟩) (atomRight ⟨5235,by decide⟩) := by
  have hs : atomSpan ⟨5235,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5235,by decide⟩ = (⟨455057101,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5235,by decide⟩ = (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5235_0_0j0
  · exact n5235_0_0j1
  · exact n5235_0_0j2
  · exact n5235_0_0j3
  · exact n5235_0_0j4
  · exact n5235_0_0j5
  · exact n5235_0_0j6
  · exact n5235_0_0j7
  · exact n5235_0_0j8
  · exact n5235_0_0j9
  · exact n5235_0_0j10
private theorem n5236_0_0j0 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t0
private theorem n5236_0_0j1 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t1
private theorem n5236_0_0j2 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t2
private theorem n5236_0_0j3 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t3
private theorem n5236_0_0j5 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t5
private theorem n5236_0_0j6 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5236_0_0v (fun _ => activeSpan128) n5236_0_0t6
private theorem n5236_0_0j7 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t7
private theorem n5236_0_0j8 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t8
private theorem n5236_0_0j9 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5236_0_0v (by simp) n5236_0_0t9
private theorem n5236_0_0j4 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5236_valid endpointValue5237_valid endpointPass5236_4
private theorem n5236_0_0j10 : SpanFeatureComponent (atomOwner ⟨5236,by decide⟩) 128 (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5236_valid endpointValue5237_valid endpointPass5236_10
theorem atomReplay5236 : Numerics.SpanFeatureBounds (atomOwner ⟨5236,by decide⟩) (atomSpan ⟨5236,by decide⟩) (atomLeft ⟨5236,by decide⟩) (atomRight ⟨5236,by decide⟩) := by
  have hs : atomSpan ⟨5236,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5236,by decide⟩ = (⟨1078670033,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5236,by decide⟩ = (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5236_0_0j0
  · exact n5236_0_0j1
  · exact n5236_0_0j2
  · exact n5236_0_0j3
  · exact n5236_0_0j4
  · exact n5236_0_0j5
  · exact n5236_0_0j6
  · exact n5236_0_0j7
  · exact n5236_0_0j8
  · exact n5236_0_0j9
  · exact n5236_0_0j10
private theorem n5237_0_0j0 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t0
private theorem n5237_0_0j1 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t1
private theorem n5237_0_0j2 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t2
private theorem n5237_0_0j3 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t3
private theorem n5237_0_0j5 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t5
private theorem n5237_0_0j6 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5237_0_0v (fun _ => activeSpan128) n5237_0_0t6
private theorem n5237_0_0j7 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t7
private theorem n5237_0_0j8 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t8
private theorem n5237_0_0j9 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5237_0_0v (by simp) n5237_0_0t9
private theorem n5237_0_0j4 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5237_valid endpointValue5238_valid endpointPass5237_4
private theorem n5237_0_0j10 : SpanFeatureComponent (atomOwner ⟨5237,by decide⟩) 128 (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5237_valid endpointValue5238_valid endpointPass5237_10
theorem atomReplay5237 : Numerics.SpanFeatureBounds (atomOwner ⟨5237,by decide⟩) (atomSpan ⟨5237,by decide⟩) (atomLeft ⟨5237,by decide⟩) (atomRight ⟨5237,by decide⟩) := by
  have hs : atomSpan ⟨5237,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5237,by decide⟩ = (⟨3640565881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5237,by decide⟩ = (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5237_0_0j0
  · exact n5237_0_0j1
  · exact n5237_0_0j2
  · exact n5237_0_0j3
  · exact n5237_0_0j4
  · exact n5237_0_0j5
  · exact n5237_0_0j6
  · exact n5237_0_0j7
  · exact n5237_0_0j8
  · exact n5237_0_0j9
  · exact n5237_0_0j10
private theorem n5238_0_0j0 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t0
private theorem n5238_0_0j1 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t1
private theorem n5238_0_0j2 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t2
private theorem n5238_0_0j3 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t3
private theorem n5238_0_0j5 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t5
private theorem n5238_0_0j6 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5238_0_0v (fun _ => activeSpan128) n5238_0_0t6
private theorem n5238_0_0j7 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t7
private theorem n5238_0_0j8 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t8
private theorem n5238_0_0j9 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5238_0_0v (by simp) n5238_0_0t9
private theorem n5238_0_0j4 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5238_valid endpointValue5239_valid endpointPass5238_4
private theorem n5238_0_0j10 : SpanFeatureComponent (atomOwner ⟨5238,by decide⟩) 128 (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) (⟨263359,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5238_valid endpointValue5239_valid endpointPass5238_10
theorem atomReplay5238 : Numerics.SpanFeatureBounds (atomOwner ⟨5238,by decide⟩) (atomSpan ⟨5238,by decide⟩) (atomLeft ⟨5238,by decide⟩) (atomRight ⟨5238,by decide⟩) := by
  have hs : atomSpan ⟨5238,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5238,by decide⟩ = (⟨29124962929,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5238,by decide⟩ = (⟨263359,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5238_0_0j0
  · exact n5238_0_0j1
  · exact n5238_0_0j2
  · exact n5238_0_0j3
  · exact n5238_0_0j4
  · exact n5238_0_0j5
  · exact n5238_0_0j6
  · exact n5238_0_0j7
  · exact n5238_0_0j8
  · exact n5238_0_0j9
  · exact n5238_0_0j10
private theorem n5239_0_0j0 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t0
private theorem n5239_0_0j1 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t1
private theorem n5239_0_0j2 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t2
private theorem n5239_0_0j3 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t3
private theorem n5239_0_0j5 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t5
private theorem n5239_0_0j6 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5239_0_0v (fun _ => activeSpan128) n5239_0_0t6
private theorem n5239_0_0j7 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t7
private theorem n5239_0_0j8 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t8
private theorem n5239_0_0j9 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5239_0_0v (by simp) n5239_0_0t9
private theorem n5239_0_0j4 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5239_valid endpointValue5240_valid endpointPass5239_4
private theorem n5239_0_0j10 : SpanFeatureComponent (atomOwner ⟨5239,by decide⟩) 128 (⟨263359,409600,by decide,by decide⟩ : ℚ) (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5239_valid endpointValue5240_valid endpointPass5239_10
theorem atomReplay5239 : Numerics.SpanFeatureBounds (atomOwner ⟨5239,by decide⟩) (atomSpan ⟨5239,by decide⟩) (atomLeft ⟨5239,by decide⟩) (atomRight ⟨5239,by decide⟩) := by
  have hs : atomSpan ⟨5239,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5239,by decide⟩ = (⟨263359,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5239,by decide⟩ = (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5239_0_0j0
  · exact n5239_0_0j1
  · exact n5239_0_0j2
  · exact n5239_0_0j3
  · exact n5239_0_0j4
  · exact n5239_0_0j5
  · exact n5239_0_0j6
  · exact n5239_0_0j7
  · exact n5239_0_0j8
  · exact n5239_0_0j9
  · exact n5239_0_0j10
private theorem n5240_0_0j0 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t0
private theorem n5240_0_0j1 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t1
private theorem n5240_0_0j2 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t2
private theorem n5240_0_0j3 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t3
private theorem n5240_0_0j5 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t5
private theorem n5240_0_0j6 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5240_0_0v (fun _ => activeSpan128) n5240_0_0t6
private theorem n5240_0_0j7 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t7
private theorem n5240_0_0j8 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t8
private theorem n5240_0_0j9 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5240_0_0v (by simp) n5240_0_0t9
private theorem n5240_0_0j4 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5240_valid endpointValue5241_valid endpointPass5240_4
private theorem n5240_0_0j10 : SpanFeatureComponent (atomOwner ⟨5240,by decide⟩) 128 (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5240_valid endpointValue5241_valid endpointPass5240_10
theorem atomReplay5240 : Numerics.SpanFeatureBounds (atomOwner ⟨5240,by decide⟩) (atomSpan ⟨5240,by decide⟩) (atomLeft ⟨5240,by decide⟩) (atomRight ⟨5240,by decide⟩) := by
  have hs : atomSpan ⟨5240,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5240,by decide⟩ = (⟨29125833839,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5240,by decide⟩ = (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5240_0_0j0
  · exact n5240_0_0j1
  · exact n5240_0_0j2
  · exact n5240_0_0j3
  · exact n5240_0_0j4
  · exact n5240_0_0j5
  · exact n5240_0_0j6
  · exact n5240_0_0j7
  · exact n5240_0_0j8
  · exact n5240_0_0j9
  · exact n5240_0_0j10
private theorem n5241_0_0j0 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t0
private theorem n5241_0_0j1 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t1
private theorem n5241_0_0j2 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t2
private theorem n5241_0_0j3 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t3
private theorem n5241_0_0j5 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t5
private theorem n5241_0_0j6 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5241_0_0v (fun _ => activeSpan128) n5241_0_0t6
private theorem n5241_0_0j7 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t7
private theorem n5241_0_0j8 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t8
private theorem n5241_0_0j9 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5241_0_0v (by simp) n5241_0_0t9
private theorem n5241_0_0j4 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5241_valid endpointValue5242_valid endpointPass5241_4
private theorem n5241_0_0j10 : SpanFeatureComponent (atomOwner ⟨5241,by decide⟩) 128 (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5241_valid endpointValue5242_valid endpointPass5241_10
theorem atomReplay5241 : Numerics.SpanFeatureBounds (atomOwner ⟨5241,by decide⟩) (atomSpan ⟨5241,by decide⟩) (atomLeft ⟨5241,by decide⟩) (atomRight ⟨5241,by decide⟩) := by
  have hs : atomSpan ⟨5241,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5241,by decide⟩ = (⟨3640783607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5241,by decide⟩ = (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5241_0_0j0
  · exact n5241_0_0j1
  · exact n5241_0_0j2
  · exact n5241_0_0j3
  · exact n5241_0_0j4
  · exact n5241_0_0j5
  · exact n5241_0_0j6
  · exact n5241_0_0j7
  · exact n5241_0_0j8
  · exact n5241_0_0j9
  · exact n5241_0_0j10
private theorem n5242_0_0j0 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t0
private theorem n5242_0_0j1 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t1
private theorem n5242_0_0j2 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t2
private theorem n5242_0_0j3 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t3
private theorem n5242_0_0j5 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t5
private theorem n5242_0_0j6 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5242_0_0v (fun _ => activeSpan128) n5242_0_0t6
private theorem n5242_0_0j7 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t7
private theorem n5242_0_0j8 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t8
private theorem n5242_0_0j9 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5242_0_0v (by simp) n5242_0_0t9
private theorem n5242_0_0j4 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5242_valid endpointValue5243_valid endpointPass5242_4
private theorem n5242_0_0j10 : SpanFeatureComponent (atomOwner ⟨5242,by decide⟩) 128 (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) (⟨455111531,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5242_valid endpointValue5243_valid endpointPass5242_10
theorem atomReplay5242 : Numerics.SpanFeatureBounds (atomOwner ⟨5242,by decide⟩) (atomSpan ⟨5242,by decide⟩) (atomLeft ⟨5242,by decide⟩) (atomRight ⟨5242,by decide⟩) := by
  have hs : atomSpan ⟨5242,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5242,by decide⟩ = (⟨1078766799,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5242,by decide⟩ = (⟨455111531,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5242_0_0j0
  · exact n5242_0_0j1
  · exact n5242_0_0j2
  · exact n5242_0_0j3
  · exact n5242_0_0j4
  · exact n5242_0_0j5
  · exact n5242_0_0j6
  · exact n5242_0_0j7
  · exact n5242_0_0j8
  · exact n5242_0_0j9
  · exact n5242_0_0j10
private theorem n5243_0_0j0 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t0
private theorem n5243_0_0j1 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t1
private theorem n5243_0_0j2 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t2
private theorem n5243_0_0j3 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t3
private theorem n5243_0_0j5 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t5
private theorem n5243_0_0j6 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5243_0_0v (fun _ => activeSpan128) n5243_0_0t6
private theorem n5243_0_0j7 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t7
private theorem n5243_0_0j8 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t8
private theorem n5243_0_0j9 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5243_0_0v (by simp) n5243_0_0t9
private theorem n5243_0_0j4 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5243_valid endpointValue5244_valid endpointPass5243_4
private theorem n5243_0_0j10 : SpanFeatureComponent (atomOwner ⟨5243,by decide⟩) 128 (⟨455111531,707788800,by decide,by decide⟩ : ℚ) (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5243_valid endpointValue5244_valid endpointPass5243_10
theorem atomReplay5243 : Numerics.SpanFeatureBounds (atomOwner ⟨5243,by decide⟩) (atomSpan ⟨5243,by decide⟩) (atomLeft ⟨5243,by decide⟩) (atomRight ⟨5243,by decide⟩) := by
  have hs : atomSpan ⟨5243,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5243,by decide⟩ = (⟨455111531,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5243,by decide⟩ = (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5243_0_0j0
  · exact n5243_0_0j1
  · exact n5243_0_0j2
  · exact n5243_0_0j3
  · exact n5243_0_0j4
  · exact n5243_0_0j5
  · exact n5243_0_0j6
  · exact n5243_0_0j7
  · exact n5243_0_0j8
  · exact n5243_0_0j9
  · exact n5243_0_0j10
private theorem n5244_0_0j0 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t0
private theorem n5244_0_0j1 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t1
private theorem n5244_0_0j2 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t2
private theorem n5244_0_0j3 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t3
private theorem n5244_0_0j5 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t5
private theorem n5244_0_0j6 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5244_0_0v (fun _ => activeSpan128) n5244_0_0t6
private theorem n5244_0_0j7 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t7
private theorem n5244_0_0j8 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t8
private theorem n5244_0_0j9 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5244_0_0v (by simp) n5244_0_0t9
private theorem n5244_0_0j4 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5244_valid endpointValue5245_valid endpointPass5244_4
private theorem n5244_0_0j10 : SpanFeatureComponent (atomOwner ⟨5244,by decide⟩) 128 (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) (⟨134851879,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5244_valid endpointValue5245_valid endpointPass5244_10
theorem atomReplay5244 : Numerics.SpanFeatureBounds (atomOwner ⟨5244,by decide⟩) (atomSpan ⟨5244,by decide⟩) (atomLeft ⟨5244,by decide⟩) (atomRight ⟨5244,by decide⟩) := by
  have hs : atomSpan ⟨5244,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5244,by decide⟩ = (⟨29127572083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5244,by decide⟩ = (⟨134851879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5244_0_0j0
  · exact n5244_0_0j1
  · exact n5244_0_0j2
  · exact n5244_0_0j3
  · exact n5244_0_0j4
  · exact n5244_0_0j5
  · exact n5244_0_0j6
  · exact n5244_0_0j7
  · exact n5244_0_0j8
  · exact n5244_0_0j9
  · exact n5244_0_0j10
private theorem n5245_0_0j0 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t0
private theorem n5245_0_0j1 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t1
private theorem n5245_0_0j2 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t2
private theorem n5245_0_0j3 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t3
private theorem n5245_0_0j5 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t5
private theorem n5245_0_0j6 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5245_0_0v (fun _ => activeSpan128) n5245_0_0t6
private theorem n5245_0_0j7 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t7
private theorem n5245_0_0j8 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t8
private theorem n5245_0_0j9 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5245_0_0v (by simp) n5245_0_0t9
private theorem n5245_0_0j4 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5245_valid endpointValue5246_valid endpointPass5245_4
private theorem n5245_0_0j10 : SpanFeatureComponent (atomOwner ⟨5245,by decide⟩) 128 (⟨134851879,209715200,by decide,by decide⟩ : ℚ) (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5245_valid endpointValue5246_valid endpointPass5245_10
theorem atomReplay5245 : Numerics.SpanFeatureBounds (atomOwner ⟨5245,by decide⟩) (atomSpan ⟨5245,by decide⟩) (atomLeft ⟨5245,by decide⟩) (atomRight ⟨5245,by decide⟩) := by
  have hs : atomSpan ⟨5245,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5245,by decide⟩ = (⟨134851879,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5245,by decide⟩ = (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5245_0_0j0
  · exact n5245_0_0j1
  · exact n5245_0_0j2
  · exact n5245_0_0j3
  · exact n5245_0_0j4
  · exact n5245_0_0j5
  · exact n5245_0_0j6
  · exact n5245_0_0j7
  · exact n5245_0_0j8
  · exact n5245_0_0j9
  · exact n5245_0_0j10
private theorem n5246_0_0j0 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t0
private theorem n5246_0_0j1 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t1
private theorem n5246_0_0j2 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t2
private theorem n5246_0_0j3 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t3
private theorem n5246_0_0j5 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t5
private theorem n5246_0_0j6 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5246_0_0v (fun _ => activeSpan128) n5246_0_0t6
private theorem n5246_0_0j7 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t7
private theorem n5246_0_0j8 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t8
private theorem n5246_0_0j9 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5246_0_0v (by simp) n5246_0_0t9
private theorem n5246_0_0j4 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5246_valid endpointValue5247_valid endpointPass5246_4
private theorem n5246_0_0j10 : SpanFeatureComponent (atomOwner ⟨5246,by decide⟩) 128 (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) (⟨56892329,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5246_valid endpointValue5247_valid endpointPass5246_10
theorem atomReplay5246 : Numerics.SpanFeatureBounds (atomOwner ⟨5246,by decide⟩) (atomSpan ⟨5246,by decide⟩) (atomLeft ⟨5246,by decide⟩) (atomRight ⟨5246,by decide⟩) := by
  have hs : atomSpan ⟨5246,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5246,by decide⟩ = (⟨29128439321,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5246,by decide⟩ = (⟨56892329,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5246_0_0j0
  · exact n5246_0_0j1
  · exact n5246_0_0j2
  · exact n5246_0_0j3
  · exact n5246_0_0j4
  · exact n5246_0_0j5
  · exact n5246_0_0j6
  · exact n5246_0_0j7
  · exact n5246_0_0j8
  · exact n5246_0_0j9
  · exact n5246_0_0j10
private theorem n5247_0_0j0 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t0
private theorem n5247_0_0j1 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t1
private theorem n5247_0_0j2 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t2
private theorem n5247_0_0j3 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t3
private theorem n5247_0_0j5 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t5
private theorem n5247_0_0j6 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes128) n5247_0_0v (fun _ => activeSpan128) n5247_0_0t6
private theorem n5247_0_0j7 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t7
private theorem n5247_0_0j8 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t8
private theorem n5247_0_0j9 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5247_0_0v (by simp) n5247_0_0t9
private theorem n5247_0_0j4 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion135.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5247_valid endpointValue5248_valid endpointPass5247_4
private theorem n5247_0_0j10 : SpanFeatureComponent (atomOwner ⟨5247,by decide⟩) 128 (⟨56892329,88473600,by decide,by decide⟩ : ℚ) (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion383.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5247_valid endpointValue5248_valid endpointPass5247_10
theorem atomReplay5247 : Numerics.SpanFeatureBounds (atomOwner ⟨5247,by decide⟩) (atomSpan ⟨5247,by decide⟩) (atomLeft ⟨5247,by decide⟩) (atomRight ⟨5247,by decide⟩) := by
  have hs : atomSpan ⟨5247,by decide⟩ = 128 := by decide +kernel
  have hl : atomLeft ⟨5247,by decide⟩ = (⟨56892329,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5247,by decide⟩ = (⟨1078863157,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5247_0_0j0
  · exact n5247_0_0j1
  · exact n5247_0_0j2
  · exact n5247_0_0j3
  · exact n5247_0_0j4
  · exact n5247_0_0j5
  · exact n5247_0_0j6
  · exact n5247_0_0j7
  · exact n5247_0_0j8
  · exact n5247_0_0j9
  · exact n5247_0_0j10

theorem replayPart163 : CoversIndices AtomReplayed 5216 5248 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5216 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5216
  · intro h
    exact atomReplay5217
  · intro h
    exact atomReplay5218
  · intro h
    exact atomReplay5219
  · intro h
    exact atomReplay5220
  · intro h
    exact atomReplay5221
  · intro h
    exact atomReplay5222
  · intro h
    exact atomReplay5223
  · intro h
    exact atomReplay5224
  · intro h
    exact atomReplay5225
  · intro h
    exact atomReplay5226
  · intro h
    exact atomReplay5227
  · intro h
    exact atomReplay5228
  · intro h
    exact atomReplay5229
  · intro h
    exact atomReplay5230
  · intro h
    exact atomReplay5231
  · intro h
    exact atomReplay5232
  · intro h
    exact atomReplay5233
  · intro h
    exact atomReplay5234
  · intro h
    exact atomReplay5235
  · intro h
    exact atomReplay5236
  · intro h
    exact atomReplay5237
  · intro h
    exact atomReplay5238
  · intro h
    exact atomReplay5239
  · intro h
    exact atomReplay5240
  · intro h
    exact atomReplay5241
  · intro h
    exact atomReplay5242
  · intro h
    exact atomReplay5243
  · intro h
    exact atomReplay5244
  · intro h
    exact atomReplay5245
  · intro h
    exact atomReplay5246
  · intro h
    exact atomReplay5247
end Frankl.CertificateFeature
