import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part280
import Frankl.CertificateFeatureReplay.Part278
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8960_0_0j0 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t0
private theorem n8960_0_0j1 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t1
private theorem n8960_0_0j2 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t2
private theorem n8960_0_0j3 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t3
private theorem n8960_0_0j5 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t5
private theorem n8960_0_0j6 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8960_0_0v (fun _ => activeSpan134) n8960_0_0t6
private theorem n8960_0_0j7 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t7
private theorem n8960_0_0j8 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t8
private theorem n8960_0_0j9 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8960_0_0v (by simp) n8960_0_0t9
private theorem n8960_0_0j4 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8960_valid endpointValue8961_valid endpointPass8960_4
private theorem n8960_0_0j10 : SpanFeatureComponent (atomOwner ⟨8960,by decide⟩) 134 (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) (⟨476453071,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8960_valid endpointValue8961_valid endpointPass8960_10
theorem atomReplay8960 : Numerics.SpanFeatureBounds (atomOwner ⟨8960,by decide⟩) (atomSpan ⟨8960,by decide⟩) (atomLeft ⟨8960,by decide⟩) (atomRight ⟨8960,by decide⟩) := by
  have hs : atomSpan ⟨8960,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8960,by decide⟩ = (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8960,by decide⟩ = (⟨476453071,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8960_0_0j0
  · exact n8960_0_0j1
  · exact n8960_0_0j2
  · exact n8960_0_0j3
  · exact n8960_0_0j4
  · exact n8960_0_0j5
  · exact n8960_0_0j6
  · exact n8960_0_0j7
  · exact n8960_0_0j8
  · exact n8960_0_0j9
  · exact n8960_0_0j10
private theorem n8961_0_0j0 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t0
private theorem n8961_0_0j1 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t1
private theorem n8961_0_0j2 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t2
private theorem n8961_0_0j3 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t3
private theorem n8961_0_0j5 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t5
private theorem n8961_0_0j6 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8961_0_0v (fun _ => activeSpan134) n8961_0_0t6
private theorem n8961_0_0j7 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t7
private theorem n8961_0_0j8 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t8
private theorem n8961_0_0j9 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8961_0_0v (by simp) n8961_0_0t9
private theorem n8961_0_0j4 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8961_valid endpointValue8962_valid endpointPass8961_4
private theorem n8961_0_0j10 : SpanFeatureComponent (atomOwner ⟨8961,by decide⟩) 134 (⟨476453071,707788800,by decide,by decide⟩ : ℚ) (⟨225877221,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8961_valid endpointValue8962_valid endpointPass8961_10
theorem atomReplay8961 : Numerics.SpanFeatureBounds (atomOwner ⟨8961,by decide⟩) (atomSpan ⟨8961,by decide⟩) (atomLeft ⟨8961,by decide⟩) (atomRight ⟨8961,by decide⟩) := by
  have hs : atomSpan ⟨8961,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8961,by decide⟩ = (⟨476453071,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8961,by decide⟩ = (⟨225877221,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8961_0_0j0
  · exact n8961_0_0j1
  · exact n8961_0_0j2
  · exact n8961_0_0j3
  · exact n8961_0_0j4
  · exact n8961_0_0j5
  · exact n8961_0_0j6
  · exact n8961_0_0j7
  · exact n8961_0_0j8
  · exact n8961_0_0j9
  · exact n8961_0_0j10
private theorem n8962_0_0j0 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t0
private theorem n8962_0_0j1 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t1
private theorem n8962_0_0j2 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t2
private theorem n8962_0_0j3 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t3
private theorem n8962_0_0j5 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t5
private theorem n8962_0_0j6 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8962_0_0v (fun _ => activeSpan134) n8962_0_0t6
private theorem n8962_0_0j7 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t7
private theorem n8962_0_0j8 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t8
private theorem n8962_0_0j9 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8962_0_0v (by simp) n8962_0_0t9
private theorem n8962_0_0j4 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8962_valid endpointValue8963_valid endpointPass8962_4
private theorem n8962_0_0j10 : SpanFeatureComponent (atomOwner ⟨8962,by decide⟩) 134 (⟨225877221,335544320,by decide,by decide⟩ : ℚ) (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8962_valid endpointValue8963_valid endpointPass8962_10
theorem atomReplay8962 : Numerics.SpanFeatureBounds (atomOwner ⟨8962,by decide⟩) (atomSpan ⟨8962,by decide⟩) (atomLeft ⟨8962,by decide⟩) (atomRight ⟨8962,by decide⟩) := by
  have hs : atomSpan ⟨8962,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8962,by decide⟩ = (⟨225877221,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8962,by decide⟩ = (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8962_0_0j0
  · exact n8962_0_0j1
  · exact n8962_0_0j2
  · exact n8962_0_0j3
  · exact n8962_0_0j4
  · exact n8962_0_0j5
  · exact n8962_0_0j6
  · exact n8962_0_0j7
  · exact n8962_0_0j8
  · exact n8962_0_0j9
  · exact n8962_0_0j10
private theorem n8963_0_0j0 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t0
private theorem n8963_0_0j1 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t1
private theorem n8963_0_0j2 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t2
private theorem n8963_0_0j3 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t3
private theorem n8963_0_0j5 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t5
private theorem n8963_0_0j6 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8963_0_0v (fun _ => activeSpan134) n8963_0_0t6
private theorem n8963_0_0j7 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t7
private theorem n8963_0_0j8 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t8
private theorem n8963_0_0j9 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8963_0_0v (by simp) n8963_0_0t9
private theorem n8963_0_0j4 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8963_valid endpointValue8964_valid endpointPass8963_4
private theorem n8963_0_0j10 : SpanFeatureComponent (atomOwner ⟨8963,by decide⟩) 134 (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8963_valid endpointValue8964_valid endpointPass8963_10
theorem atomReplay8963 : Numerics.SpanFeatureBounds (atomOwner ⟨8963,by decide⟩) (atomSpan ⟨8963,by decide⟩) (atomLeft ⟨8963,by decide⟩) (atomRight ⟨8963,by decide⟩) := by
  have hs : atomSpan ⟨8963,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8963,by decide⟩ = (⟨3811731589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8963,by decide⟩ = (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8963_0_0j0
  · exact n8963_0_0j1
  · exact n8963_0_0j2
  · exact n8963_0_0j3
  · exact n8963_0_0j4
  · exact n8963_0_0j5
  · exact n8963_0_0j6
  · exact n8963_0_0j7
  · exact n8963_0_0j8
  · exact n8963_0_0j9
  · exact n8963_0_0j10
private theorem n8964_0_0j0 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t0
private theorem n8964_0_0j1 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t1
private theorem n8964_0_0j2 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t2
private theorem n8964_0_0j3 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t3
private theorem n8964_0_0j5 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t5
private theorem n8964_0_0j6 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8964_0_0v (fun _ => activeSpan134) n8964_0_0t6
private theorem n8964_0_0j7 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t7
private theorem n8964_0_0j8 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t8
private theorem n8964_0_0j9 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8964_0_0v (by simp) n8964_0_0t9
private theorem n8964_0_0j4 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8964_valid endpointValue8965_valid endpointPass8964_4
private theorem n8964_0_0j10 : SpanFeatureComponent (atomOwner ⟨8964,by decide⟩) 134 (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) (⟨88237,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8964_valid endpointValue8965_valid endpointPass8964_10
theorem atomReplay8964 : Numerics.SpanFeatureBounds (atomOwner ⟨8964,by decide⟩) (atomSpan ⟨8964,by decide⟩) (atomLeft ⟨8964,by decide⟩) (atomRight ⟨8964,by decide⟩) := by
  have hs : atomSpan ⟨8964,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8964,by decide⟩ = (⟨30494280169,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8964,by decide⟩ = (⟨88237,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8964_0_0j0
  · exact n8964_0_0j1
  · exact n8964_0_0j2
  · exact n8964_0_0j3
  · exact n8964_0_0j4
  · exact n8964_0_0j5
  · exact n8964_0_0j6
  · exact n8964_0_0j7
  · exact n8964_0_0j8
  · exact n8964_0_0j9
  · exact n8964_0_0j10
private theorem n8965_0_0j0 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t0
private theorem n8965_0_0j1 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t1
private theorem n8965_0_0j2 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t2
private theorem n8965_0_0j3 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t3
private theorem n8965_0_0j5 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t5
private theorem n8965_0_0j6 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8965_0_0v (fun _ => activeSpan134) n8965_0_0t6
private theorem n8965_0_0j7 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t7
private theorem n8965_0_0j8 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t8
private theorem n8965_0_0j9 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8965_0_0v (by simp) n8965_0_0t9
private theorem n8965_0_0j4 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8965_valid endpointValue8966_valid endpointPass8965_4
private theorem n8965_0_0j10 : SpanFeatureComponent (atomOwner ⟨8965,by decide⟩) 134 (⟨88237,131072,by decide,by decide⟩ : ℚ) (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8965_valid endpointValue8966_valid endpointPass8965_10
theorem atomReplay8965 : Numerics.SpanFeatureBounds (atomOwner ⟨8965,by decide⟩) (atomSpan ⟨8965,by decide⟩) (atomLeft ⟨8965,by decide⟩) (atomRight ⟨8965,by decide⟩) := by
  have hs : atomSpan ⟨8965,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8965,by decide⟩ = (⟨88237,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8965,by decide⟩ = (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8965_0_0j0
  · exact n8965_0_0j1
  · exact n8965_0_0j2
  · exact n8965_0_0j3
  · exact n8965_0_0j4
  · exact n8965_0_0j5
  · exact n8965_0_0j6
  · exact n8965_0_0j7
  · exact n8965_0_0j8
  · exact n8965_0_0j9
  · exact n8965_0_0j10
private theorem n8966_0_0j0 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t0
private theorem n8966_0_0j1 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t1
private theorem n8966_0_0j2 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t2
private theorem n8966_0_0j3 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t3
private theorem n8966_0_0j5 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t5
private theorem n8966_0_0j6 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8966_0_0v (fun _ => activeSpan134) n8966_0_0t6
private theorem n8966_0_0j7 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t7
private theorem n8966_0_0j8 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t8
private theorem n8966_0_0j9 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8966_0_0v (by simp) n8966_0_0t9
private theorem n8966_0_0j4 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8966_valid endpointValue8967_valid endpointPass8966_4
private theorem n8966_0_0j10 : SpanFeatureComponent (atomOwner ⟨8966,by decide⟩) 134 (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8966_valid endpointValue8967_valid endpointPass8966_10
theorem atomReplay8966 : Numerics.SpanFeatureBounds (atomOwner ⟨8966,by decide⟩) (atomSpan ⟨8966,by decide⟩) (atomLeft ⟨8966,by decide⟩) (atomRight ⟨8966,by decide⟩) := by
  have hs : atomSpan ⟨8966,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8966,by decide⟩ = (⟨30495133799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8966,by decide⟩ = (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8966_0_0j0
  · exact n8966_0_0j1
  · exact n8966_0_0j2
  · exact n8966_0_0j3
  · exact n8966_0_0j4
  · exact n8966_0_0j5
  · exact n8966_0_0j6
  · exact n8966_0_0j7
  · exact n8966_0_0j8
  · exact n8966_0_0j9
  · exact n8966_0_0j10
private theorem n8967_0_0j0 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t0
private theorem n8967_0_0j1 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t1
private theorem n8967_0_0j2 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t2
private theorem n8967_0_0j3 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t3
private theorem n8967_0_0j5 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t5
private theorem n8967_0_0j6 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8967_0_0v (fun _ => activeSpan134) n8967_0_0t6
private theorem n8967_0_0j7 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t7
private theorem n8967_0_0j8 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t8
private theorem n8967_0_0j9 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8967_0_0v (by simp) n8967_0_0t9
private theorem n8967_0_0j4 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8967_valid endpointValue8968_valid endpointPass8967_4
private theorem n8967_0_0j10 : SpanFeatureComponent (atomOwner ⟨8967,by decide⟩) 134 (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8967_valid endpointValue8968_valid endpointPass8967_10
theorem atomReplay8967 : Numerics.SpanFeatureBounds (atomOwner ⟨8967,by decide⟩) (atomSpan ⟨8967,by decide⟩) (atomLeft ⟨8967,by decide⟩) (atomRight ⟨8967,by decide⟩) := by
  have hs : atomSpan ⟨8967,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8967,by decide⟩ = (⟨762388999,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8967,by decide⟩ = (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8967_0_0j0
  · exact n8967_0_0j1
  · exact n8967_0_0j2
  · exact n8967_0_0j3
  · exact n8967_0_0j4
  · exact n8967_0_0j5
  · exact n8967_0_0j6
  · exact n8967_0_0j7
  · exact n8967_0_0j8
  · exact n8967_0_0j9
  · exact n8967_0_0j10
private theorem n8968_0_0j0 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t0
private theorem n8968_0_0j1 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t1
private theorem n8968_0_0j2 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t2
private theorem n8968_0_0j3 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t3
private theorem n8968_0_0j5 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t5
private theorem n8968_0_0j6 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8968_0_0v (fun _ => activeSpan134) n8968_0_0t6
private theorem n8968_0_0j7 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t7
private theorem n8968_0_0j8 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t8
private theorem n8968_0_0j9 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8968_0_0v (by simp) n8968_0_0t9
private theorem n8968_0_0j4 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8968_valid endpointValue8969_valid endpointPass8968_4
private theorem n8968_0_0j10 : SpanFeatureComponent (atomOwner ⟨8968,by decide⟩) 134 (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) (⟨476506421,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8968_valid endpointValue8969_valid endpointPass8968_10
theorem atomReplay8968 : Numerics.SpanFeatureBounds (atomOwner ⟨8968,by decide⟩) (atomSpan ⟨8968,by decide⟩) (atomLeft ⟨8968,by decide⟩) (atomRight ⟨8968,by decide⟩) := by
  have hs : atomSpan ⟨8968,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8968,by decide⟩ = (⟨1129480951,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8968,by decide⟩ = (⟨476506421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8968_0_0j0
  · exact n8968_0_0j1
  · exact n8968_0_0j2
  · exact n8968_0_0j3
  · exact n8968_0_0j4
  · exact n8968_0_0j5
  · exact n8968_0_0j6
  · exact n8968_0_0j7
  · exact n8968_0_0j8
  · exact n8968_0_0j9
  · exact n8968_0_0j10
private theorem n8969_0_0j0 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t0
private theorem n8969_0_0j1 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t1
private theorem n8969_0_0j2 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t2
private theorem n8969_0_0j3 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t3
private theorem n8969_0_0j5 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t5
private theorem n8969_0_0j6 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8969_0_0v (fun _ => activeSpan134) n8969_0_0t6
private theorem n8969_0_0j7 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t7
private theorem n8969_0_0j8 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t8
private theorem n8969_0_0j9 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8969_0_0v (by simp) n8969_0_0t9
private theorem n8969_0_0j4 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8969_valid endpointValue8970_valid endpointPass8969_4
private theorem n8969_0_0j10 : SpanFeatureComponent (atomOwner ⟨8969,by decide⟩) 134 (⟨476506421,707788800,by decide,by decide⟩ : ℚ) (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8969_valid endpointValue8970_valid endpointPass8969_10
theorem atomReplay8969 : Numerics.SpanFeatureBounds (atomOwner ⟨8969,by decide⟩) (atomSpan ⟨8969,by decide⟩) (atomLeft ⟨8969,by decide⟩) (atomRight ⟨8969,by decide⟩) := by
  have hs : atomSpan ⟨8969,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8969,by decide⟩ = (⟨476506421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8969,by decide⟩ = (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8969_0_0j0
  · exact n8969_0_0j1
  · exact n8969_0_0j2
  · exact n8969_0_0j3
  · exact n8969_0_0j4
  · exact n8969_0_0j5
  · exact n8969_0_0j6
  · exact n8969_0_0j7
  · exact n8969_0_0j8
  · exact n8969_0_0j9
  · exact n8969_0_0j10
private theorem n8970_0_0j0 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t0
private theorem n8970_0_0j1 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t1
private theorem n8970_0_0j2 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t2
private theorem n8970_0_0j3 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t3
private theorem n8970_0_0j5 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t5
private theorem n8970_0_0j6 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8970_0_0v (fun _ => activeSpan134) n8970_0_0t6
private theorem n8970_0_0j7 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t7
private theorem n8970_0_0j8 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t8
private theorem n8970_0_0j9 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8970_0_0v (by simp) n8970_0_0t9
private theorem n8970_0_0j4 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8970_valid endpointValue8971_valid endpointPass8970_4
private theorem n8970_0_0j10 : SpanFeatureComponent (atomOwner ⟨8970,by decide⟩) 134 (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) (⟨141191019,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8970_valid endpointValue8971_valid endpointPass8970_10
theorem atomReplay8970 : Numerics.SpanFeatureBounds (atomOwner ⟨8970,by decide⟩) (atomSpan ⟨8970,by decide⟩) (atomLeft ⟨8970,by decide⟩) (atomRight ⟨8970,by decide⟩) := by
  have hs : atomSpan ⟨8970,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8970,by decide⟩ = (⟨6099367151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8970,by decide⟩ = (⟨141191019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8970_0_0j0
  · exact n8970_0_0j1
  · exact n8970_0_0j2
  · exact n8970_0_0j3
  · exact n8970_0_0j4
  · exact n8970_0_0j5
  · exact n8970_0_0j6
  · exact n8970_0_0j7
  · exact n8970_0_0j8
  · exact n8970_0_0j9
  · exact n8970_0_0j10
private theorem n8971_0_0j0 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t0
private theorem n8971_0_0j1 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t1
private theorem n8971_0_0j2 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t2
private theorem n8971_0_0j3 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t3
private theorem n8971_0_0j5 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t5
private theorem n8971_0_0j6 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8971_0_0v (fun _ => activeSpan134) n8971_0_0t6
private theorem n8971_0_0j7 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t7
private theorem n8971_0_0j8 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t8
private theorem n8971_0_0j9 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8971_0_0v (by simp) n8971_0_0t9
private theorem n8971_0_0j4 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8971_valid endpointValue8972_valid endpointPass8971_4
private theorem n8971_0_0j10 : SpanFeatureComponent (atomOwner ⟨8971,by decide⟩) 134 (⟨141191019,209715200,by decide,by decide⟩ : ℚ) (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8971_valid endpointValue8972_valid endpointPass8971_10
theorem atomReplay8971 : Numerics.SpanFeatureBounds (atomOwner ⟨8971,by decide⟩) (atomSpan ⟨8971,by decide⟩) (atomLeft ⟨8971,by decide⟩) (atomRight ⟨8971,by decide⟩) := by
  have hs : atomSpan ⟨8971,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8971,by decide⟩ = (⟨141191019,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8971,by decide⟩ = (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8971_0_0j0
  · exact n8971_0_0j1
  · exact n8971_0_0j2
  · exact n8971_0_0j3
  · exact n8971_0_0j4
  · exact n8971_0_0j5
  · exact n8971_0_0j6
  · exact n8971_0_0j7
  · exact n8971_0_0j8
  · exact n8971_0_0j9
  · exact n8971_0_0j10
private theorem n8972_0_0j0 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t0
private theorem n8972_0_0j1 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t1
private theorem n8972_0_0j2 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t2
private theorem n8972_0_0j3 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t3
private theorem n8972_0_0j5 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t5
private theorem n8972_0_0j6 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8972_0_0v (fun _ => activeSpan134) n8972_0_0t6
private theorem n8972_0_0j7 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t7
private theorem n8972_0_0j8 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t8
private theorem n8972_0_0j9 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8972_0_0v (by simp) n8972_0_0t9
private theorem n8972_0_0j4 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8972_valid endpointValue8973_valid endpointPass8972_4
private theorem n8972_0_0j10 : SpanFeatureComponent (atomOwner ⟨8972,by decide⟩) 134 (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) (⟨7445827,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8972_valid endpointValue8973_valid endpointPass8972_10
theorem atomReplay8972 : Numerics.SpanFeatureBounds (atomOwner ⟨8972,by decide⟩) (atomSpan ⟨8972,by decide⟩) (atomLeft ⟨8972,by decide⟩) (atomRight ⟨8972,by decide⟩) := by
  have hs : atomSpan ⟨8972,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8972,by decide⟩ = (⟨6099536797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8972,by decide⟩ = (⟨7445827,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8972_0_0j0
  · exact n8972_0_0j1
  · exact n8972_0_0j2
  · exact n8972_0_0j3
  · exact n8972_0_0j4
  · exact n8972_0_0j5
  · exact n8972_0_0j6
  · exact n8972_0_0j7
  · exact n8972_0_0j8
  · exact n8972_0_0j9
  · exact n8972_0_0j10
private theorem n8973_0_0j0 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t0
private theorem n8973_0_0j1 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t1
private theorem n8973_0_0j2 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t2
private theorem n8973_0_0j3 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t3
private theorem n8973_0_0j5 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t5
private theorem n8973_0_0j6 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8973_0_0v (fun _ => activeSpan134) n8973_0_0t6
private theorem n8973_0_0j7 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t7
private theorem n8973_0_0j8 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t8
private theorem n8973_0_0j9 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8973_0_0v (by simp) n8973_0_0t9
private theorem n8973_0_0j4 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8973_valid endpointValue8974_valid endpointPass8973_4
private theorem n8973_0_0j10 : SpanFeatureComponent (atomOwner ⟨8973,by decide⟩) 134 (⟨7445827,11059200,by decide,by decide⟩ : ℚ) (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8973_valid endpointValue8974_valid endpointPass8973_10
theorem atomReplay8973 : Numerics.SpanFeatureBounds (atomOwner ⟨8973,by decide⟩) (atomSpan ⟨8973,by decide⟩) (atomLeft ⟨8973,by decide⟩) (atomRight ⟨8973,by decide⟩) := by
  have hs : atomSpan ⟨8973,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8973,by decide⟩ = (⟨7445827,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8973,by decide⟩ = (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8973_0_0j0
  · exact n8973_0_0j1
  · exact n8973_0_0j2
  · exact n8973_0_0j3
  · exact n8973_0_0j4
  · exact n8973_0_0j5
  · exact n8973_0_0j6
  · exact n8973_0_0j7
  · exact n8973_0_0j8
  · exact n8973_0_0j9
  · exact n8973_0_0j10
private theorem n8974_0_0j0 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t0
private theorem n8974_0_0j1 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t1
private theorem n8974_0_0j2 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t2
private theorem n8974_0_0j3 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t3
private theorem n8974_0_0j5 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t5
private theorem n8974_0_0j6 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8974_0_0v (fun _ => activeSpan134) n8974_0_0t6
private theorem n8974_0_0j7 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t7
private theorem n8974_0_0j8 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t8
private theorem n8974_0_0j9 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8974_0_0v (by simp) n8974_0_0t9
private theorem n8974_0_0j4 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8974_valid endpointValue8975_valid endpointPass8974_4
private theorem n8974_0_0j10 : SpanFeatureComponent (atomOwner ⟨8974,by decide⟩) 134 (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8974_valid endpointValue8975_valid endpointPass8974_10
theorem atomReplay8974 : Numerics.SpanFeatureBounds (atomOwner ⟨8974,by decide⟩) (atomSpan ⟨8974,by decide⟩) (atomLeft ⟨8974,by decide⟩) (atomRight ⟨8974,by decide⟩) := by
  have hs : atomSpan ⟨8974,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8974,by decide⟩ = (⟨1129575197,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8974,by decide⟩ = (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8974_0_0j0
  · exact n8974_0_0j1
  · exact n8974_0_0j2
  · exact n8974_0_0j3
  · exact n8974_0_0j4
  · exact n8974_0_0j5
  · exact n8974_0_0j6
  · exact n8974_0_0j7
  · exact n8974_0_0j8
  · exact n8974_0_0j9
  · exact n8974_0_0j10
private theorem n8975_0_0j0 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t0
private theorem n8975_0_0j1 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t1
private theorem n8975_0_0j2 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t2
private theorem n8975_0_0j3 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t3
private theorem n8975_0_0j5 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t5
private theorem n8975_0_0j6 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8975_0_0v (fun _ => activeSpan134) n8975_0_0t6
private theorem n8975_0_0j7 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t7
private theorem n8975_0_0j8 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t8
private theorem n8975_0_0j9 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8975_0_0v (by simp) n8975_0_0t9
private theorem n8975_0_0j4 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8975_valid endpointValue8976_valid endpointPass8975_4
private theorem n8975_0_0j10 : SpanFeatureComponent (atomOwner ⟨8975,by decide⟩) 134 (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8975_valid endpointValue8976_valid endpointPass8975_10
theorem atomReplay8975 : Numerics.SpanFeatureBounds (atomOwner ⟨8975,by decide⟩) (atomSpan ⟨8975,by decide⟩) (atomLeft ⟨8975,by decide⟩) (atomRight ⟨8975,by decide⟩) := by
  have hs : atomSpan ⟨8975,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8975,by decide⟩ = (⟨762473819,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8975,by decide⟩ = (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8975_0_0j0
  · exact n8975_0_0j1
  · exact n8975_0_0j2
  · exact n8975_0_0j3
  · exact n8975_0_0j4
  · exact n8975_0_0j5
  · exact n8975_0_0j6
  · exact n8975_0_0j7
  · exact n8975_0_0j8
  · exact n8975_0_0j9
  · exact n8975_0_0j10
private theorem n8976_0_0j0 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t0
private theorem n8976_0_0j1 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t1
private theorem n8976_0_0j2 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t2
private theorem n8976_0_0j3 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t3
private theorem n8976_0_0j5 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t5
private theorem n8976_0_0j6 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8976_0_0v (fun _ => activeSpan134) n8976_0_0t6
private theorem n8976_0_0j7 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t7
private theorem n8976_0_0j8 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t8
private theorem n8976_0_0j9 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8976_0_0v (by simp) n8976_0_0t9
private theorem n8976_0_0j4 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8976_valid endpointValue8977_valid endpointPass8976_4
private theorem n8976_0_0j10 : SpanFeatureComponent (atomOwner ⟨8976,by decide⟩) 134 (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) (⟨3530069,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8976_valid endpointValue8977_valid endpointPass8976_10
theorem atomReplay8976 : Numerics.SpanFeatureBounds (atomOwner ⟨8976,by decide⟩) (atomSpan ⟨8976,by decide⟩) (atomLeft ⟨8976,by decide⟩) (atomRight ⟨8976,by decide⟩) := by
  have hs : atomSpan ⟨8976,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8976,by decide⟩ = (⟨30499374709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8976,by decide⟩ = (⟨3530069,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8976_0_0j0
  · exact n8976_0_0j1
  · exact n8976_0_0j2
  · exact n8976_0_0j3
  · exact n8976_0_0j4
  · exact n8976_0_0j5
  · exact n8976_0_0j6
  · exact n8976_0_0j7
  · exact n8976_0_0j8
  · exact n8976_0_0j9
  · exact n8976_0_0j10
private theorem n8977_0_0j0 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t0
private theorem n8977_0_0j1 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t1
private theorem n8977_0_0j2 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t2
private theorem n8977_0_0j3 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t3
private theorem n8977_0_0j5 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t5
private theorem n8977_0_0j6 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8977_0_0v (fun _ => activeSpan134) n8977_0_0t6
private theorem n8977_0_0j7 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t7
private theorem n8977_0_0j8 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t8
private theorem n8977_0_0j9 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8977_0_0v (by simp) n8977_0_0t9
private theorem n8977_0_0j4 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8977_valid endpointValue8978_valid endpointPass8977_4
private theorem n8977_0_0j10 : SpanFeatureComponent (atomOwner ⟨8977,by decide⟩) 134 (⟨3530069,5242880,by decide,by decide⟩ : ℚ) (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8977_valid endpointValue8978_valid endpointPass8977_10
theorem atomReplay8977 : Numerics.SpanFeatureBounds (atomOwner ⟨8977,by decide⟩) (atomSpan ⟨8977,by decide⟩) (atomLeft ⟨8977,by decide⟩) (atomRight ⟨8977,by decide⟩) := by
  have hs : atomSpan ⟨8977,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8977,by decide⟩ = (⟨3530069,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8977,by decide⟩ = (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8977_0_0j0
  · exact n8977_0_0j1
  · exact n8977_0_0j2
  · exact n8977_0_0j3
  · exact n8977_0_0j4
  · exact n8977_0_0j5
  · exact n8977_0_0j6
  · exact n8977_0_0j7
  · exact n8977_0_0j8
  · exact n8977_0_0j9
  · exact n8977_0_0j10
private theorem n8978_0_0j0 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t0
private theorem n8978_0_0j1 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t1
private theorem n8978_0_0j2 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t2
private theorem n8978_0_0j3 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t3
private theorem n8978_0_0j5 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t5
private theorem n8978_0_0j6 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8978_0_0v (fun _ => activeSpan134) n8978_0_0t6
private theorem n8978_0_0j7 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t7
private theorem n8978_0_0j8 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t8
private theorem n8978_0_0j9 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8978_0_0v (by simp) n8978_0_0t9
private theorem n8978_0_0j4 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8978_valid endpointValue8979_valid endpointPass8978_4
private theorem n8978_0_0j10 : SpanFeatureComponent (atomOwner ⟨8978,by decide⟩) 134 (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8978_valid endpointValue8979_valid endpointPass8978_10
theorem atomReplay8978 : Numerics.SpanFeatureBounds (atomOwner ⟨8978,by decide⟩) (atomSpan ⟨8978,by decide⟩) (atomLeft ⟨8978,by decide⟩) (atomRight ⟨8978,by decide⟩) := by
  have hs : atomSpan ⟨8978,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8978,by decide⟩ = (⟨30500217107,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8978,by decide⟩ = (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8978_0_0j0
  · exact n8978_0_0j1
  · exact n8978_0_0j2
  · exact n8978_0_0j3
  · exact n8978_0_0j4
  · exact n8978_0_0j5
  · exact n8978_0_0j6
  · exact n8978_0_0j7
  · exact n8978_0_0j8
  · exact n8978_0_0j9
  · exact n8978_0_0j10
private theorem n8979_0_0j0 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t0
private theorem n8979_0_0j1 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t1
private theorem n8979_0_0j2 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t2
private theorem n8979_0_0j3 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t3
private theorem n8979_0_0j5 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t5
private theorem n8979_0_0j6 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8979_0_0v (fun _ => activeSpan134) n8979_0_0t6
private theorem n8979_0_0j7 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t7
private theorem n8979_0_0j8 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t8
private theorem n8979_0_0j9 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8979_0_0v (by simp) n8979_0_0t9
private theorem n8979_0_0j4 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8979_valid endpointValue8980_valid endpointPass8979_4
private theorem n8979_0_0j10 : SpanFeatureComponent (atomOwner ⟨8979,by decide⟩) 134 (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) (⟨225933759,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8979_valid endpointValue8980_valid endpointPass8979_10
theorem atomReplay8979 : Numerics.SpanFeatureBounds (atomOwner ⟨8979,by decide⟩) (atomSpan ⟨8979,by decide⟩) (atomLeft ⟨8979,by decide⟩) (atomRight ⟨8979,by decide⟩) := by
  have hs : atomSpan ⟨8979,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8979,by decide⟩ = (⟨3812579693,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8979,by decide⟩ = (⟨225933759,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8979_0_0j0
  · exact n8979_0_0j1
  · exact n8979_0_0j2
  · exact n8979_0_0j3
  · exact n8979_0_0j4
  · exact n8979_0_0j5
  · exact n8979_0_0j6
  · exact n8979_0_0j7
  · exact n8979_0_0j8
  · exact n8979_0_0j9
  · exact n8979_0_0j10
private theorem n8980_0_0j0 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t0
private theorem n8980_0_0j1 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t1
private theorem n8980_0_0j2 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t2
private theorem n8980_0_0j3 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t3
private theorem n8980_0_0j5 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t5
private theorem n8980_0_0j6 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8980_0_0v (fun _ => activeSpan134) n8980_0_0t6
private theorem n8980_0_0j7 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t7
private theorem n8980_0_0j8 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t8
private theorem n8980_0_0j9 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8980_0_0v (by simp) n8980_0_0t9
private theorem n8980_0_0j4 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8980_valid endpointValue8981_valid endpointPass8980_4
private theorem n8980_0_0j10 : SpanFeatureComponent (atomOwner ⟨8980,by decide⟩) 134 (⟨225933759,335544320,by decide,by decide⟩ : ℚ) (⟨59573197,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8980_valid endpointValue8981_valid endpointPass8980_10
theorem atomReplay8980 : Numerics.SpanFeatureBounds (atomOwner ⟨8980,by decide⟩) (atomSpan ⟨8980,by decide⟩) (atomLeft ⟨8980,by decide⟩) (atomRight ⟨8980,by decide⟩) := by
  have hs : atomSpan ⟨8980,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8980,by decide⟩ = (⟨225933759,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8980,by decide⟩ = (⟨59573197,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8980_0_0j0
  · exact n8980_0_0j1
  · exact n8980_0_0j2
  · exact n8980_0_0j3
  · exact n8980_0_0j4
  · exact n8980_0_0j5
  · exact n8980_0_0j6
  · exact n8980_0_0j7
  · exact n8980_0_0j8
  · exact n8980_0_0j9
  · exact n8980_0_0j10
private theorem n8981_0_0j0 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t0
private theorem n8981_0_0j1 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t1
private theorem n8981_0_0j2 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t2
private theorem n8981_0_0j3 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t3
private theorem n8981_0_0j5 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t5
private theorem n8981_0_0j6 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8981_0_0v (fun _ => activeSpan134) n8981_0_0t6
private theorem n8981_0_0j7 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t7
private theorem n8981_0_0j8 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t8
private theorem n8981_0_0j9 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8981_0_0v (by simp) n8981_0_0t9
private theorem n8981_0_0j4 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8981_valid endpointValue8982_valid endpointPass8981_4
private theorem n8981_0_0j10 : SpanFeatureComponent (atomOwner ⟨8981,by decide⟩) 134 (⟨59573197,88473600,by decide,by decide⟩ : ℚ) (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8981_valid endpointValue8982_valid endpointPass8981_10
theorem atomReplay8981 : Numerics.SpanFeatureBounds (atomOwner ⟨8981,by decide⟩) (atomSpan ⟨8981,by decide⟩) (atomLeft ⟨8981,by decide⟩) (atomRight ⟨8981,by decide⟩) := by
  have hs : atomSpan ⟨8981,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8981,by decide⟩ = (⟨59573197,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8981,by decide⟩ = (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8981_0_0j0
  · exact n8981_0_0j1
  · exact n8981_0_0j2
  · exact n8981_0_0j3
  · exact n8981_0_0j4
  · exact n8981_0_0j5
  · exact n8981_0_0j6
  · exact n8981_0_0j7
  · exact n8981_0_0j8
  · exact n8981_0_0j9
  · exact n8981_0_0j10
private theorem n8982_0_0j0 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t0
private theorem n8982_0_0j1 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t1
private theorem n8982_0_0j2 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t2
private theorem n8982_0_0j3 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t3
private theorem n8982_0_0j5 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t5
private theorem n8982_0_0j6 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8982_0_0v (fun _ => activeSpan134) n8982_0_0t6
private theorem n8982_0_0j7 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t7
private theorem n8982_0_0j8 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t8
private theorem n8982_0_0j9 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8982_0_0v (by simp) n8982_0_0t9
private theorem n8982_0_0j4 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8982_valid endpointValue8983_valid endpointPass8982_4
private theorem n8982_0_0j10 : SpanFeatureComponent (atomOwner ⟨8982,by decide⟩) 134 (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) (⟨141214417,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8982_valid endpointValue8983_valid endpointPass8982_10
theorem atomReplay8982 : Numerics.SpanFeatureBounds (atomOwner ⟨8982,by decide⟩) (atomSpan ⟨8982,by decide⟩) (atomLeft ⟨8982,by decide⟩) (atomRight ⟨8982,by decide⟩) := by
  have hs : atomSpan ⟨8982,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8982,by decide⟩ = (⟨6100379147,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8982,by decide⟩ = (⟨141214417,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8982_0_0j0
  · exact n8982_0_0j1
  · exact n8982_0_0j2
  · exact n8982_0_0j3
  · exact n8982_0_0j4
  · exact n8982_0_0j5
  · exact n8982_0_0j6
  · exact n8982_0_0j7
  · exact n8982_0_0j8
  · exact n8982_0_0j9
  · exact n8982_0_0j10
private theorem n8983_0_0j0 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t0
private theorem n8983_0_0j1 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t1
private theorem n8983_0_0j2 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t2
private theorem n8983_0_0j3 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t3
private theorem n8983_0_0j5 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t5
private theorem n8983_0_0j6 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8983_0_0v (fun _ => activeSpan134) n8983_0_0t6
private theorem n8983_0_0j7 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t7
private theorem n8983_0_0j8 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t8
private theorem n8983_0_0j9 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8983_0_0v (by simp) n8983_0_0t9
private theorem n8983_0_0j4 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8983_valid endpointValue8984_valid endpointPass8983_4
private theorem n8983_0_0j10 : SpanFeatureComponent (atomOwner ⟨8983,by decide⟩) 134 (⟨141214417,209715200,by decide,by decide⟩ : ℚ) (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8983_valid endpointValue8984_valid endpointPass8983_10
theorem atomReplay8983 : Numerics.SpanFeatureBounds (atomOwner ⟨8983,by decide⟩) (atomSpan ⟨8983,by decide⟩) (atomLeft ⟨8983,by decide⟩) (atomRight ⟨8983,by decide⟩) := by
  have hs : atomSpan ⟨8983,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8983,by decide⟩ = (⟨141214417,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8983,by decide⟩ = (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8983_0_0j0
  · exact n8983_0_0j1
  · exact n8983_0_0j2
  · exact n8983_0_0j3
  · exact n8983_0_0j4
  · exact n8983_0_0j5
  · exact n8983_0_0j6
  · exact n8983_0_0j7
  · exact n8983_0_0j8
  · exact n8983_0_0j9
  · exact n8983_0_0j10
private theorem n8984_0_0j0 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t0
private theorem n8984_0_0j1 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t1
private theorem n8984_0_0j2 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t2
private theorem n8984_0_0j3 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t3
private theorem n8984_0_0j5 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t5
private theorem n8984_0_0j6 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8984_0_0v (fun _ => activeSpan134) n8984_0_0t6
private theorem n8984_0_0j7 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t7
private theorem n8984_0_0j8 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t8
private theorem n8984_0_0j9 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8984_0_0v (by simp) n8984_0_0t9
private theorem n8984_0_0j4 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8984_valid endpointValue8985_valid endpointPass8984_4
private theorem n8984_0_0j10 : SpanFeatureComponent (atomOwner ⟨8984,by decide⟩) 134 (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) (⟨95322341,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8984_valid endpointValue8985_valid endpointPass8984_10
theorem atomReplay8984 : Numerics.SpanFeatureBounds (atomOwner ⟨8984,by decide⟩) (atomSpan ⟨8984,by decide⟩) (atomLeft ⟨8984,by decide⟩) (atomRight ⟨8984,by decide⟩) := by
  have hs : atomSpan ⟨8984,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8984,by decide⟩ = (⟨30502731869,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8984,by decide⟩ = (⟨95322341,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8984_0_0j0
  · exact n8984_0_0j1
  · exact n8984_0_0j2
  · exact n8984_0_0j3
  · exact n8984_0_0j4
  · exact n8984_0_0j5
  · exact n8984_0_0j6
  · exact n8984_0_0j7
  · exact n8984_0_0j8
  · exact n8984_0_0j9
  · exact n8984_0_0j10
private theorem n8985_0_0j0 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t0
private theorem n8985_0_0j1 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t1
private theorem n8985_0_0j2 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t2
private theorem n8985_0_0j3 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t3
private theorem n8985_0_0j5 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t5
private theorem n8985_0_0j6 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8985_0_0v (fun _ => activeSpan134) n8985_0_0t6
private theorem n8985_0_0j7 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t7
private theorem n8985_0_0j8 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t8
private theorem n8985_0_0j9 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8985_0_0v (by simp) n8985_0_0t9
private theorem n8985_0_0j4 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8985_valid endpointValue8986_valid endpointPass8985_4
private theorem n8985_0_0j10 : SpanFeatureComponent (atomOwner ⟨8985,by decide⟩) 134 (⟨95322341,141557760,by decide,by decide⟩ : ℚ) (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8985_valid endpointValue8986_valid endpointPass8985_10
theorem atomReplay8985 : Numerics.SpanFeatureBounds (atomOwner ⟨8985,by decide⟩) (atomSpan ⟨8985,by decide⟩) (atomLeft ⟨8985,by decide⟩) (atomRight ⟨8985,by decide⟩) := by
  have hs : atomSpan ⟨8985,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8985,by decide⟩ = (⟨95322341,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8985,by decide⟩ = (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8985_0_0j0
  · exact n8985_0_0j1
  · exact n8985_0_0j2
  · exact n8985_0_0j3
  · exact n8985_0_0j4
  · exact n8985_0_0j5
  · exact n8985_0_0j6
  · exact n8985_0_0j7
  · exact n8985_0_0j8
  · exact n8985_0_0j9
  · exact n8985_0_0j10
private theorem n8986_0_0j0 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t0
private theorem n8986_0_0j1 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t1
private theorem n8986_0_0j2 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t2
private theorem n8986_0_0j3 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t3
private theorem n8986_0_0j5 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t5
private theorem n8986_0_0j6 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8986_0_0v (fun _ => activeSpan134) n8986_0_0t6
private theorem n8986_0_0j7 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t7
private theorem n8986_0_0j8 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t8
private theorem n8986_0_0j9 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8986_0_0v (by simp) n8986_0_0t9
private theorem n8986_0_0j4 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8986_valid endpointValue8987_valid endpointPass8986_4
private theorem n8986_0_0j10 : SpanFeatureComponent (atomOwner ⟨8986,by decide⟩) 134 (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8986_valid endpointValue8987_valid endpointPass8986_10
theorem atomReplay8986 : Numerics.SpanFeatureBounds (atomOwner ⟨8986,by decide⟩) (atomSpan ⟨8986,by decide⟩) (atomLeft ⟨8986,by decide⟩) (atomRight ⟨8986,by decide⟩) := by
  have hs : atomSpan ⟨8986,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8986,by decide⟩ = (⟨1129761697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8986,by decide⟩ = (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8986_0_0j0
  · exact n8986_0_0j1
  · exact n8986_0_0j2
  · exact n8986_0_0j3
  · exact n8986_0_0j4
  · exact n8986_0_0j5
  · exact n8986_0_0j6
  · exact n8986_0_0j7
  · exact n8986_0_0j8
  · exact n8986_0_0j9
  · exact n8986_0_0j10
private theorem n8987_0_0j0 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t0
private theorem n8987_0_0j1 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t1
private theorem n8987_0_0j2 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t2
private theorem n8987_0_0j3 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t3
private theorem n8987_0_0j5 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t5
private theorem n8987_0_0j6 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8987_0_0v (fun _ => activeSpan134) n8987_0_0t6
private theorem n8987_0_0j7 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t7
private theorem n8987_0_0j8 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t8
private theorem n8987_0_0j9 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8987_0_0v (by simp) n8987_0_0t9
private theorem n8987_0_0j4 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8987_valid endpointValue8988_valid endpointPass8987_4
private theorem n8987_0_0j10 : SpanFeatureComponent (atomOwner ⟨8987,by decide⟩) 134 (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8987_valid endpointValue8988_valid endpointPass8987_10
theorem atomReplay8987 : Numerics.SpanFeatureBounds (atomOwner ⟨8987,by decide⟩) (atomSpan ⟨8987,by decide⟩) (atomLeft ⟨8987,by decide⟩) (atomRight ⟨8987,by decide⟩) := by
  have hs : atomSpan ⟨8987,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8987,by decide⟩ = (⟨762599549,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8987,by decide⟩ = (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8987_0_0j0
  · exact n8987_0_0j1
  · exact n8987_0_0j2
  · exact n8987_0_0j3
  · exact n8987_0_0j4
  · exact n8987_0_0j5
  · exact n8987_0_0j6
  · exact n8987_0_0j7
  · exact n8987_0_0j8
  · exact n8987_0_0j9
  · exact n8987_0_0j10
private theorem n8988_0_0j0 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t0
private theorem n8988_0_0j1 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t1
private theorem n8988_0_0j2 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t2
private theorem n8988_0_0j3 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t3
private theorem n8988_0_0j5 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t5
private theorem n8988_0_0j6 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8988_0_0v (fun _ => activeSpan134) n8988_0_0t6
private theorem n8988_0_0j7 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t7
private theorem n8988_0_0j8 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t8
private theorem n8988_0_0j9 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8988_0_0v (by simp) n8988_0_0t9
private theorem n8988_0_0j4 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8988_valid endpointValue8989_valid endpointPass8988_4
private theorem n8988_0_0j10 : SpanFeatureComponent (atomOwner ⟨8988,by decide⟩) 134 (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) (⟨34479,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8988_valid endpointValue8989_valid endpointPass8988_10
theorem atomReplay8988 : Numerics.SpanFeatureBounds (atomOwner ⟨8988,by decide⟩) (atomSpan ⟨8988,by decide⟩) (atomLeft ⟨8988,by decide⟩) (atomRight ⟨8988,by decide⟩) := by
  have hs : atomSpan ⟨8988,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8988,by decide⟩ = (⟨30504397537,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8988,by decide⟩ = (⟨34479,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8988_0_0j0
  · exact n8988_0_0j1
  · exact n8988_0_0j2
  · exact n8988_0_0j3
  · exact n8988_0_0j4
  · exact n8988_0_0j5
  · exact n8988_0_0j6
  · exact n8988_0_0j7
  · exact n8988_0_0j8
  · exact n8988_0_0j9
  · exact n8988_0_0j10
private theorem n8989_0_0j0 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t0
private theorem n8989_0_0j1 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t1
private theorem n8989_0_0j2 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t2
private theorem n8989_0_0j3 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t3
private theorem n8989_0_0j5 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t5
private theorem n8989_0_0j6 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8989_0_0v (fun _ => activeSpan134) n8989_0_0t6
private theorem n8989_0_0j7 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t7
private theorem n8989_0_0j8 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t8
private theorem n8989_0_0j9 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8989_0_0v (by simp) n8989_0_0t9
private theorem n8989_0_0j4 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8989_valid endpointValue8990_valid endpointPass8989_4
private theorem n8989_0_0j10 : SpanFeatureComponent (atomOwner ⟨8989,by decide⟩) 134 (⟨34479,51200,by decide,by decide⟩ : ℚ) (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8989_valid endpointValue8990_valid endpointPass8989_10
theorem atomReplay8989 : Numerics.SpanFeatureBounds (atomOwner ⟨8989,by decide⟩) (atomSpan ⟨8989,by decide⟩) (atomLeft ⟨8989,by decide⟩) (atomRight ⟨8989,by decide⟩) := by
  have hs : atomSpan ⟨8989,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8989,by decide⟩ = (⟨34479,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8989,by decide⟩ = (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8989_0_0j0
  · exact n8989_0_0j1
  · exact n8989_0_0j2
  · exact n8989_0_0j3
  · exact n8989_0_0j4
  · exact n8989_0_0j5
  · exact n8989_0_0j6
  · exact n8989_0_0j7
  · exact n8989_0_0j8
  · exact n8989_0_0j9
  · exact n8989_0_0j10
private theorem n8990_0_0j0 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t0
private theorem n8990_0_0j1 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t1
private theorem n8990_0_0j2 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t2
private theorem n8990_0_0j3 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t3
private theorem n8990_0_0j5 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t5
private theorem n8990_0_0j6 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8990_0_0v (fun _ => activeSpan134) n8990_0_0t6
private theorem n8990_0_0j7 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t7
private theorem n8990_0_0j8 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t8
private theorem n8990_0_0j9 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8990_0_0v (by simp) n8990_0_0t9
private theorem n8990_0_0j4 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8990_valid endpointValue8991_valid endpointPass8990_4
private theorem n8990_0_0j10 : SpanFeatureComponent (atomOwner ⟨8990,by decide⟩) 134 (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8990_valid endpointValue8991_valid endpointPass8990_10
theorem atomReplay8990 : Numerics.SpanFeatureBounds (atomOwner ⟨8990,by decide⟩) (atomSpan ⟨8990,by decide⟩) (atomLeft ⟨8990,by decide⟩) (atomRight ⟨8990,by decide⟩) := by
  have hs : atomSpan ⟨8990,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8990,by decide⟩ = (⟨1220209079,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8990,by decide⟩ = (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8990_0_0j0
  · exact n8990_0_0j1
  · exact n8990_0_0j2
  · exact n8990_0_0j3
  · exact n8990_0_0j4
  · exact n8990_0_0j5
  · exact n8990_0_0j6
  · exact n8990_0_0j7
  · exact n8990_0_0j8
  · exact n8990_0_0j9
  · exact n8990_0_0j10
private theorem n8991_0_0j0 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t0
private theorem n8991_0_0j1 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t1
private theorem n8991_0_0j2 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t2
private theorem n8991_0_0j3 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t3
private theorem n8991_0_0j5 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t5
private theorem n8991_0_0j6 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8991_0_0v (fun _ => activeSpan134) n8991_0_0t6
private theorem n8991_0_0j7 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t7
private theorem n8991_0_0j8 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t8
private theorem n8991_0_0j9 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8991_0_0v (by simp) n8991_0_0t9
private theorem n8991_0_0j4 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8991_valid endpointValue8992_valid endpointPass8991_4
private theorem n8991_0_0j10 : SpanFeatureComponent (atomOwner ⟨8991,by decide⟩) 134 (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) (⟨225970771,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8991_valid endpointValue8992_valid endpointPass8991_10
theorem atomReplay8991 : Numerics.SpanFeatureBounds (atomOwner ⟨8991,by decide⟩) (atomSpan ⟨8991,by decide⟩) (atomLeft ⟨8991,by decide⟩) (atomRight ⟨8991,by decide⟩) := by
  have hs : atomSpan ⟨8991,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8991,by decide⟩ = (⟨3813205103,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8991,by decide⟩ = (⟨225970771,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8991_0_0j0
  · exact n8991_0_0j1
  · exact n8991_0_0j2
  · exact n8991_0_0j3
  · exact n8991_0_0j4
  · exact n8991_0_0j5
  · exact n8991_0_0j6
  · exact n8991_0_0j7
  · exact n8991_0_0j8
  · exact n8991_0_0j9
  · exact n8991_0_0j10

theorem replayPart280 : CoversIndices AtomReplayed 8960 8992 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8960 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8960
  · intro h
    exact atomReplay8961
  · intro h
    exact atomReplay8962
  · intro h
    exact atomReplay8963
  · intro h
    exact atomReplay8964
  · intro h
    exact atomReplay8965
  · intro h
    exact atomReplay8966
  · intro h
    exact atomReplay8967
  · intro h
    exact atomReplay8968
  · intro h
    exact atomReplay8969
  · intro h
    exact atomReplay8970
  · intro h
    exact atomReplay8971
  · intro h
    exact atomReplay8972
  · intro h
    exact atomReplay8973
  · intro h
    exact atomReplay8974
  · intro h
    exact atomReplay8975
  · intro h
    exact atomReplay8976
  · intro h
    exact atomReplay8977
  · intro h
    exact atomReplay8978
  · intro h
    exact atomReplay8979
  · intro h
    exact atomReplay8980
  · intro h
    exact atomReplay8981
  · intro h
    exact atomReplay8982
  · intro h
    exact atomReplay8983
  · intro h
    exact atomReplay8984
  · intro h
    exact atomReplay8985
  · intro h
    exact atomReplay8986
  · intro h
    exact atomReplay8987
  · intro h
    exact atomReplay8988
  · intro h
    exact atomReplay8989
  · intro h
    exact atomReplay8990
  · intro h
    exact atomReplay8991
end Frankl.CertificateFeature
