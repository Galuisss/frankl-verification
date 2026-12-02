import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part105
import Frankl.CertificateFeatureReplay.Part103
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3360_0_0j0 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t0
private theorem n3360_0_0j1 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t1
private theorem n3360_0_0j2 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t2
private theorem n3360_0_0j3 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t3
private theorem n3360_0_0j5 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t5
private theorem n3360_0_0j6 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3360_0_0v (fun _ => activeSpan125) n3360_0_0t6
private theorem n3360_0_0j7 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t7
private theorem n3360_0_0j8 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t8
private theorem n3360_0_0j9 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3360_0_0v (by simp) n3360_0_0t9
private theorem n3360_0_0j4 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3360_valid endpointValue3361_valid endpointPass3360_4
private theorem n3360_0_0j10 : SpanFeatureComponent (atomOwner ⟨3360,by decide⟩) 125 (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) (⟨131657603,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3360_valid endpointValue3361_valid endpointPass3360_10
theorem atomReplay3360 : Numerics.SpanFeatureBounds (atomOwner ⟨3360,by decide⟩) (atomSpan ⟨3360,by decide⟩) (atomLeft ⟨3360,by decide⟩) (atomRight ⟨3360,by decide⟩) := by
  have hs : atomSpan ⟨3360,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3360,by decide⟩ = (⟨28437602491,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3360,by decide⟩ = (⟨131657603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3360_0_0j0
  · exact n3360_0_0j1
  · exact n3360_0_0j2
  · exact n3360_0_0j3
  · exact n3360_0_0j4
  · exact n3360_0_0j5
  · exact n3360_0_0j6
  · exact n3360_0_0j7
  · exact n3360_0_0j8
  · exact n3360_0_0j9
  · exact n3360_0_0j10
private theorem n3361_0_0j0 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t0
private theorem n3361_0_0j1 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t1
private theorem n3361_0_0j2 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t2
private theorem n3361_0_0j3 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t3
private theorem n3361_0_0j5 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t5
private theorem n3361_0_0j6 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3361_0_0v (fun _ => activeSpan125) n3361_0_0t6
private theorem n3361_0_0j7 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t7
private theorem n3361_0_0j8 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t8
private theorem n3361_0_0j9 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3361_0_0v (by simp) n3361_0_0t9
private theorem n3361_0_0j4 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3361_valid endpointValue3362_valid endpointPass3361_4
private theorem n3361_0_0j10 : SpanFeatureComponent (atomOwner ⟨3361,by decide⟩) 125 (⟨131657603,209715200,by decide,by decide⟩ : ℚ) (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3361_valid endpointValue3362_valid endpointPass3361_10
theorem atomReplay3361 : Numerics.SpanFeatureBounds (atomOwner ⟨3361,by decide⟩) (atomSpan ⟨3361,by decide⟩) (atomLeft ⟨3361,by decide⟩) (atomRight ⟨3361,by decide⟩) := by
  have hs : atomSpan ⟨3361,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3361,by decide⟩ = (⟨131657603,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3361,by decide⟩ = (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3361_0_0j0
  · exact n3361_0_0j1
  · exact n3361_0_0j2
  · exact n3361_0_0j3
  · exact n3361_0_0j4
  · exact n3361_0_0j5
  · exact n3361_0_0j6
  · exact n3361_0_0j7
  · exact n3361_0_0j8
  · exact n3361_0_0j9
  · exact n3361_0_0j10
private theorem n3362_0_0j0 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t0
private theorem n3362_0_0j1 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t1
private theorem n3362_0_0j2 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t2
private theorem n3362_0_0j3 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t3
private theorem n3362_0_0j5 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t5
private theorem n3362_0_0j6 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3362_0_0v (fun _ => activeSpan125) n3362_0_0t6
private theorem n3362_0_0j7 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t7
private theorem n3362_0_0j8 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t8
private theorem n3362_0_0j9 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3362_0_0v (by simp) n3362_0_0t9
private theorem n3362_0_0j4 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3362_valid endpointValue3363_valid endpointPass3362_4
private theorem n3362_0_0j10 : SpanFeatureComponent (atomOwner ⟨3362,by decide⟩) 125 (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) (⟨867887,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3362_valid endpointValue3363_valid endpointPass3362_10
theorem atomReplay3362 : Numerics.SpanFeatureBounds (atomOwner ⟨3362,by decide⟩) (atomSpan ⟨3362,by decide⟩) (atomLeft ⟨3362,by decide⟩) (atomRight ⟨3362,by decide⟩) := by
  have hs : atomSpan ⟨3362,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3362,by decide⟩ = (⟨1137539273,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3362,by decide⟩ = (⟨867887,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3362_0_0j0
  · exact n3362_0_0j1
  · exact n3362_0_0j2
  · exact n3362_0_0j3
  · exact n3362_0_0j4
  · exact n3362_0_0j5
  · exact n3362_0_0j6
  · exact n3362_0_0j7
  · exact n3362_0_0j8
  · exact n3362_0_0j9
  · exact n3362_0_0j10
private theorem n3363_0_0j0 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t0
private theorem n3363_0_0j1 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t1
private theorem n3363_0_0j2 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t2
private theorem n3363_0_0j3 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t3
private theorem n3363_0_0j5 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t5
private theorem n3363_0_0j6 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3363_0_0v (fun _ => activeSpan125) n3363_0_0t6
private theorem n3363_0_0j7 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t7
private theorem n3363_0_0j8 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t8
private theorem n3363_0_0j9 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3363_0_0v (by simp) n3363_0_0t9
private theorem n3363_0_0j4 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3363_valid endpointValue3364_valid endpointPass3363_4
private theorem n3363_0_0j10 : SpanFeatureComponent (atomOwner ⟨3363,by decide⟩) 125 (⟨867887,1382400,by decide,by decide⟩ : ℚ) (⟨210661929,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3363_valid endpointValue3364_valid endpointPass3363_10
theorem atomReplay3363 : Numerics.SpanFeatureBounds (atomOwner ⟨3363,by decide⟩) (atomSpan ⟨3363,by decide⟩) (atomLeft ⟨3363,by decide⟩) (atomRight ⟨3363,by decide⟩) := by
  have hs : atomSpan ⟨3363,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3363,by decide⟩ = (⟨867887,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3363,by decide⟩ = (⟨210661929,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3363_0_0j0
  · exact n3363_0_0j1
  · exact n3363_0_0j2
  · exact n3363_0_0j3
  · exact n3363_0_0j4
  · exact n3363_0_0j5
  · exact n3363_0_0j6
  · exact n3363_0_0j7
  · exact n3363_0_0j8
  · exact n3363_0_0j9
  · exact n3363_0_0j10
private theorem n3364_0_0j0 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t0
private theorem n3364_0_0j1 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t1
private theorem n3364_0_0j2 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t2
private theorem n3364_0_0j3 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t3
private theorem n3364_0_0j5 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t5
private theorem n3364_0_0j6 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3364_0_0v (fun _ => activeSpan125) n3364_0_0t6
private theorem n3364_0_0j7 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t7
private theorem n3364_0_0j8 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t8
private theorem n3364_0_0j9 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3364_0_0v (by simp) n3364_0_0t9
private theorem n3364_0_0j4 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3364_valid endpointValue3365_valid endpointPass3364_4
private theorem n3364_0_0j10 : SpanFeatureComponent (atomOwner ⟨3364,by decide⟩) 125 (⟨210661929,335544320,by decide,by decide⟩ : ℚ) (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3364_valid endpointValue3365_valid endpointPass3364_10
theorem atomReplay3364 : Numerics.SpanFeatureBounds (atomOwner ⟨3364,by decide⟩) (atomSpan ⟨3364,by decide⟩) (atomLeft ⟨3364,by decide⟩) (atomRight ⟨3364,by decide⟩) := by
  have hs : atomSpan ⟨3364,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3364,by decide⟩ = (⟨210661929,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3364,by decide⟩ = (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3364_0_0j0
  · exact n3364_0_0j1
  · exact n3364_0_0j2
  · exact n3364_0_0j3
  · exact n3364_0_0j4
  · exact n3364_0_0j5
  · exact n3364_0_0j6
  · exact n3364_0_0j7
  · exact n3364_0_0j8
  · exact n3364_0_0j9
  · exact n3364_0_0j10
private theorem n3365_0_0j0 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t0
private theorem n3365_0_0j1 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t1
private theorem n3365_0_0j2 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t2
private theorem n3365_0_0j3 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t3
private theorem n3365_0_0j5 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t5
private theorem n3365_0_0j6 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3365_0_0v (fun _ => activeSpan125) n3365_0_0t6
private theorem n3365_0_0j7 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t7
private theorem n3365_0_0j8 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t8
private theorem n3365_0_0j9 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3365_0_0v (by simp) n3365_0_0t9
private theorem n3365_0_0j4 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3365_valid endpointValue3366_valid endpointPass3365_4
private theorem n3365_0_0j10 : SpanFeatureComponent (atomOwner ⟨3365,by decide⟩) 125 (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3365_valid endpointValue3366_valid endpointPass3365_10
theorem atomReplay3365 : Numerics.SpanFeatureBounds (atomOwner ⟨3365,by decide⟩) (atomSpan ⟨3365,by decide⟩) (atomLeft ⟨3365,by decide⟩) (atomRight ⟨3365,by decide⟩) := by
  have hs : atomSpan ⟨3365,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3365,by decide⟩ = (⟨3554974927,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3365,by decide⟩ = (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3365_0_0j0
  · exact n3365_0_0j1
  · exact n3365_0_0j2
  · exact n3365_0_0j3
  · exact n3365_0_0j4
  · exact n3365_0_0j5
  · exact n3365_0_0j6
  · exact n3365_0_0j7
  · exact n3365_0_0j8
  · exact n3365_0_0j9
  · exact n3365_0_0j10
private theorem n3366_0_0j0 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t0
private theorem n3366_0_0j1 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t1
private theorem n3366_0_0j2 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t2
private theorem n3366_0_0j3 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t3
private theorem n3366_0_0j5 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t5
private theorem n3366_0_0j6 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3366_0_0v (fun _ => activeSpan125) n3366_0_0t6
private theorem n3366_0_0j7 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t7
private theorem n3366_0_0j8 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t8
private theorem n3366_0_0j9 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3366_0_0v (by simp) n3366_0_0t9
private theorem n3366_0_0j4 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3366_valid endpointValue3367_valid endpointPass3366_4
private theorem n3366_0_0j10 : SpanFeatureComponent (atomOwner ⟨3366,by decide⟩) 125 (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) (⟨658349,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3366_valid endpointValue3367_valid endpointPass3366_10
theorem atomReplay3366 : Numerics.SpanFeatureBounds (atomOwner ⟨3366,by decide⟩) (atomSpan ⟨3366,by decide⟩) (atomLeft ⟨3366,by decide⟩) (atomRight ⟨3366,by decide⟩) := by
  have hs : atomSpan ⟨3366,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3366,by decide⟩ = (⟨28440238213,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3366,by decide⟩ = (⟨658349,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3366_0_0j0
  · exact n3366_0_0j1
  · exact n3366_0_0j2
  · exact n3366_0_0j3
  · exact n3366_0_0j4
  · exact n3366_0_0j5
  · exact n3366_0_0j6
  · exact n3366_0_0j7
  · exact n3366_0_0j8
  · exact n3366_0_0j9
  · exact n3366_0_0j10
private theorem n3367_0_0j0 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t0
private theorem n3367_0_0j1 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t1
private theorem n3367_0_0j2 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t2
private theorem n3367_0_0j3 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t3
private theorem n3367_0_0j5 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t5
private theorem n3367_0_0j6 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3367_0_0v (fun _ => activeSpan125) n3367_0_0t6
private theorem n3367_0_0j7 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t7
private theorem n3367_0_0j8 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t8
private theorem n3367_0_0j9 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3367_0_0v (by simp) n3367_0_0t9
private theorem n3367_0_0j4 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3367_valid endpointValue3368_valid endpointPass3367_4
private theorem n3367_0_0j10 : SpanFeatureComponent (atomOwner ⟨3367,by decide⟩) 125 (⟨658349,1048576,by decide,by decide⟩ : ℚ) (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3367_valid endpointValue3368_valid endpointPass3367_10
theorem atomReplay3367 : Numerics.SpanFeatureBounds (atomOwner ⟨3367,by decide⟩) (atomSpan ⟨3367,by decide⟩) (atomLeft ⟨3367,by decide⟩) (atomRight ⟨3367,by decide⟩) := by
  have hs : atomSpan ⟨3367,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3367,by decide⟩ = (⟨658349,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3367,by decide⟩ = (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3367_0_0j0
  · exact n3367_0_0j1
  · exact n3367_0_0j2
  · exact n3367_0_0j3
  · exact n3367_0_0j4
  · exact n3367_0_0j5
  · exact n3367_0_0j6
  · exact n3367_0_0j7
  · exact n3367_0_0j8
  · exact n3367_0_0j9
  · exact n3367_0_0j10
private theorem n3368_0_0j0 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t0
private theorem n3368_0_0j1 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t1
private theorem n3368_0_0j2 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t2
private theorem n3368_0_0j3 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t3
private theorem n3368_0_0j5 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t5
private theorem n3368_0_0j6 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3368_0_0v (fun _ => activeSpan125) n3368_0_0t6
private theorem n3368_0_0j7 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t7
private theorem n3368_0_0j8 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t8
private theorem n3368_0_0j9 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3368_0_0v (by simp) n3368_0_0t9
private theorem n3368_0_0j4 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3368_valid endpointValue3369_valid endpointPass3368_4
private theorem n3368_0_0j10 : SpanFeatureComponent (atomOwner ⟨3368,by decide⟩) 125 (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3368_valid endpointValue3369_valid endpointPass3368_10
theorem atomReplay3368 : Numerics.SpanFeatureBounds (atomOwner ⟨3368,by decide⟩) (atomSpan ⟨3368,by decide⟩) (atomLeft ⟨3368,by decide⟩) (atomRight ⟨3368,by decide⟩) := by
  have hs : atomSpan ⟨3368,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3368,by decide⟩ = (⟨28441115171,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3368,by decide⟩ = (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3368_0_0j0
  · exact n3368_0_0j1
  · exact n3368_0_0j2
  · exact n3368_0_0j3
  · exact n3368_0_0j4
  · exact n3368_0_0j5
  · exact n3368_0_0j6
  · exact n3368_0_0j7
  · exact n3368_0_0j8
  · exact n3368_0_0j9
  · exact n3368_0_0j10
private theorem n3369_0_0j0 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t0
private theorem n3369_0_0j1 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t1
private theorem n3369_0_0j2 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t2
private theorem n3369_0_0j3 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t3
private theorem n3369_0_0j5 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t5
private theorem n3369_0_0j6 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3369_0_0v (fun _ => activeSpan125) n3369_0_0t6
private theorem n3369_0_0j7 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t7
private theorem n3369_0_0j8 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t8
private theorem n3369_0_0j9 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3369_0_0v (by simp) n3369_0_0t9
private theorem n3369_0_0j4 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3369_valid endpointValue3370_valid endpointPass3369_4
private theorem n3369_0_0j10 : SpanFeatureComponent (atomOwner ⟨3369,by decide⟩) 125 (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3369_valid endpointValue3370_valid endpointPass3369_10
theorem atomReplay3369 : Numerics.SpanFeatureBounds (atomOwner ⟨3369,by decide⟩) (atomSpan ⟨3369,by decide⟩) (atomLeft ⟨3369,by decide⟩) (atomRight ⟨3369,by decide⟩) := by
  have hs : atomSpan ⟨3369,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3369,by decide⟩ = (⟨711038833,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3369,by decide⟩ = (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3369_0_0j0
  · exact n3369_0_0j1
  · exact n3369_0_0j2
  · exact n3369_0_0j3
  · exact n3369_0_0j4
  · exact n3369_0_0j5
  · exact n3369_0_0j6
  · exact n3369_0_0j7
  · exact n3369_0_0j8
  · exact n3369_0_0j9
  · exact n3369_0_0j10
private theorem n3370_0_0j0 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t0
private theorem n3370_0_0j1 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t1
private theorem n3370_0_0j2 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t2
private theorem n3370_0_0j3 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t3
private theorem n3370_0_0j5 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t5
private theorem n3370_0_0j6 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3370_0_0v (fun _ => activeSpan125) n3370_0_0t6
private theorem n3370_0_0j7 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t7
private theorem n3370_0_0j8 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t8
private theorem n3370_0_0j9 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3370_0_0v (by simp) n3370_0_0t9
private theorem n3370_0_0j4 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3370_valid endpointValue3371_valid endpointPass3370_4
private theorem n3370_0_0j10 : SpanFeatureComponent (atomOwner ⟨3370,by decide⟩) 125 (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) (⟨55551619,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3370_valid endpointValue3371_valid endpointPass3370_10
theorem atomReplay3370 : Numerics.SpanFeatureBounds (atomOwner ⟨3370,by decide⟩) (atomSpan ⟨3370,by decide⟩) (atomLeft ⟨3370,by decide⟩) (atomRight ⟨3370,by decide⟩) := by
  have hs : atomSpan ⟨3370,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3370,by decide⟩ = (⟨1053407083,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3370,by decide⟩ = (⟨55551619,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3370_0_0j0
  · exact n3370_0_0j1
  · exact n3370_0_0j2
  · exact n3370_0_0j3
  · exact n3370_0_0j4
  · exact n3370_0_0j5
  · exact n3370_0_0j6
  · exact n3370_0_0j7
  · exact n3370_0_0j8
  · exact n3370_0_0j9
  · exact n3370_0_0j10
private theorem n3371_0_0j0 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t0
private theorem n3371_0_0j1 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t1
private theorem n3371_0_0j2 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t2
private theorem n3371_0_0j3 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t3
private theorem n3371_0_0j5 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t5
private theorem n3371_0_0j6 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3371_0_0v (fun _ => activeSpan125) n3371_0_0t6
private theorem n3371_0_0j7 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t7
private theorem n3371_0_0j8 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t8
private theorem n3371_0_0j9 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3371_0_0v (by simp) n3371_0_0t9
private theorem n3371_0_0j4 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3371_valid endpointValue3372_valid endpointPass3371_4
private theorem n3371_0_0j10 : SpanFeatureComponent (atomOwner ⟨3371,by decide⟩) 125 (⟨55551619,88473600,by decide,by decide⟩ : ℚ) (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3371_valid endpointValue3372_valid endpointPass3371_10
theorem atomReplay3371 : Numerics.SpanFeatureBounds (atomOwner ⟨3371,by decide⟩) (atomSpan ⟨3371,by decide⟩) (atomLeft ⟨3371,by decide⟩) (atomRight ⟨3371,by decide⟩) := by
  have hs : atomSpan ⟨3371,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3371,by decide⟩ = (⟨55551619,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3371,by decide⟩ = (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3371_0_0j0
  · exact n3371_0_0j1
  · exact n3371_0_0j2
  · exact n3371_0_0j3
  · exact n3371_0_0j4
  · exact n3371_0_0j5
  · exact n3371_0_0j6
  · exact n3371_0_0j7
  · exact n3371_0_0j8
  · exact n3371_0_0j9
  · exact n3371_0_0j10
private theorem n3372_0_0j0 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t0
private theorem n3372_0_0j1 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t1
private theorem n3372_0_0j2 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t2
private theorem n3372_0_0j3 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t3
private theorem n3372_0_0j5 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t5
private theorem n3372_0_0j6 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3372_0_0v (fun _ => activeSpan125) n3372_0_0t6
private theorem n3372_0_0j7 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t7
private theorem n3372_0_0j8 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t8
private theorem n3372_0_0j9 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3372_0_0v (by simp) n3372_0_0t9
private theorem n3372_0_0j4 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3372_valid endpointValue3373_valid endpointPass3372_4
private theorem n3372_0_0j10 : SpanFeatureComponent (atomOwner ⟨3372,by decide⟩) 125 (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) (⟨131681961,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3372_valid endpointValue3373_valid endpointPass3372_10
theorem atomReplay3372 : Numerics.SpanFeatureBounds (atomOwner ⟨3372,by decide⟩) (atomSpan ⟨3372,by decide⟩) (atomLeft ⟨3372,by decide⟩) (atomRight ⟨3372,by decide⟩) := by
  have hs : atomSpan ⟨3372,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3372,by decide⟩ = (⟨1137714655,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3372,by decide⟩ = (⟨131681961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3372_0_0j0
  · exact n3372_0_0j1
  · exact n3372_0_0j2
  · exact n3372_0_0j3
  · exact n3372_0_0j4
  · exact n3372_0_0j5
  · exact n3372_0_0j6
  · exact n3372_0_0j7
  · exact n3372_0_0j8
  · exact n3372_0_0j9
  · exact n3372_0_0j10
private theorem n3373_0_0j0 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t0
private theorem n3373_0_0j1 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t1
private theorem n3373_0_0j2 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t2
private theorem n3373_0_0j3 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t3
private theorem n3373_0_0j5 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t5
private theorem n3373_0_0j6 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3373_0_0v (fun _ => activeSpan125) n3373_0_0t6
private theorem n3373_0_0j7 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t7
private theorem n3373_0_0j8 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t8
private theorem n3373_0_0j9 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3373_0_0v (by simp) n3373_0_0t9
private theorem n3373_0_0j4 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3373_valid endpointValue3374_valid endpointPass3373_4
private theorem n3373_0_0j10 : SpanFeatureComponent (atomOwner ⟨3373,by decide⟩) 125 (⟨131681961,209715200,by decide,by decide⟩ : ℚ) (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3373_valid endpointValue3374_valid endpointPass3373_10
theorem atomReplay3373 : Numerics.SpanFeatureBounds (atomOwner ⟨3373,by decide⟩) (atomSpan ⟨3373,by decide⟩) (atomLeft ⟨3373,by decide⟩) (atomRight ⟨3373,by decide⟩) := by
  have hs : atomSpan ⟨3373,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3373,by decide⟩ = (⟨131681961,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3373,by decide⟩ = (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3373_0_0j0
  · exact n3373_0_0j1
  · exact n3373_0_0j2
  · exact n3373_0_0j3
  · exact n3373_0_0j4
  · exact n3373_0_0j5
  · exact n3373_0_0j6
  · exact n3373_0_0j7
  · exact n3373_0_0j8
  · exact n3373_0_0j9
  · exact n3373_0_0j10
private theorem n3374_0_0j0 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t0
private theorem n3374_0_0j1 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t1
private theorem n3374_0_0j2 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t2
private theorem n3374_0_0j3 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t3
private theorem n3374_0_0j5 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t5
private theorem n3374_0_0j6 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3374_0_0v (fun _ => activeSpan125) n3374_0_0t6
private theorem n3374_0_0j7 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t7
private theorem n3374_0_0j8 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t8
private theorem n3374_0_0j9 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3374_0_0v (by simp) n3374_0_0t9
private theorem n3374_0_0j4 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3374_valid endpointValue3375_valid endpointPass3374_4
private theorem n3374_0_0j10 : SpanFeatureComponent (atomOwner ⟨3374,by decide⟩) 125 (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) (⟨444440269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3374_valid endpointValue3375_valid endpointPass3374_10
theorem atomReplay3374 : Numerics.SpanFeatureBounds (atomOwner ⟨3374,by decide⟩) (atomSpan ⟨3374,by decide⟩) (atomLeft ⟨3374,by decide⟩) (atomRight ⟨3374,by decide⟩) := by
  have hs : atomSpan ⟨3374,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3374,by decide⟩ = (⟨1137749621,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3374,by decide⟩ = (⟨444440269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3374_0_0j0
  · exact n3374_0_0j1
  · exact n3374_0_0j2
  · exact n3374_0_0j3
  · exact n3374_0_0j4
  · exact n3374_0_0j5
  · exact n3374_0_0j6
  · exact n3374_0_0j7
  · exact n3374_0_0j8
  · exact n3374_0_0j9
  · exact n3374_0_0j10
private theorem n3375_0_0j0 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t0
private theorem n3375_0_0j1 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t1
private theorem n3375_0_0j2 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t2
private theorem n3375_0_0j3 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t3
private theorem n3375_0_0j5 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t5
private theorem n3375_0_0j6 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3375_0_0v (fun _ => activeSpan125) n3375_0_0t6
private theorem n3375_0_0j7 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t7
private theorem n3375_0_0j8 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t8
private theorem n3375_0_0j9 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3375_0_0v (by simp) n3375_0_0t9
private theorem n3375_0_0j4 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3375_valid endpointValue3376_valid endpointPass3375_4
private theorem n3375_0_0j10 : SpanFeatureComponent (atomOwner ⟨3375,by decide⟩) 125 (⟨444440269,707788800,by decide,by decide⟩ : ℚ) (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3375_valid endpointValue3376_valid endpointPass3375_10
theorem atomReplay3375 : Numerics.SpanFeatureBounds (atomOwner ⟨3375,by decide⟩) (atomSpan ⟨3375,by decide⟩) (atomLeft ⟨3375,by decide⟩) (atomRight ⟨3375,by decide⟩) := by
  have hs : atomSpan ⟨3375,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3375,by decide⟩ = (⟨444440269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3375,by decide⟩ = (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3375_0_0j0
  · exact n3375_0_0j1
  · exact n3375_0_0j2
  · exact n3375_0_0j3
  · exact n3375_0_0j4
  · exact n3375_0_0j5
  · exact n3375_0_0j6
  · exact n3375_0_0j7
  · exact n3375_0_0j8
  · exact n3375_0_0j9
  · exact n3375_0_0j10
private theorem n3376_0_0j0 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t0
private theorem n3376_0_0j1 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t1
private theorem n3376_0_0j2 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t2
private theorem n3376_0_0j3 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t3
private theorem n3376_0_0j5 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t5
private theorem n3376_0_0j6 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3376_0_0v (fun _ => activeSpan125) n3376_0_0t6
private theorem n3376_0_0j7 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t7
private theorem n3376_0_0j8 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t8
private theorem n3376_0_0j9 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3376_0_0v (by simp) n3376_0_0t9
private theorem n3376_0_0j4 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3376_valid endpointValue3377_valid endpointPass3376_4
private theorem n3376_0_0j10 : SpanFeatureComponent (atomOwner ⟨3376,by decide⟩) 125 (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) (⟨142225249,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3376_valid endpointValue3377_valid endpointPass3376_10
theorem atomReplay3376 : Numerics.SpanFeatureBounds (atomOwner ⟨3376,by decide⟩) (atomSpan ⟨3376,by decide⟩) (atomLeft ⟨3376,by decide⟩) (atomRight ⟨3376,by decide⟩) := by
  have hs : atomSpan ⟨3376,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3376,by decide⟩ = (⟨1053504209,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3376,by decide⟩ = (⟨142225249,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3376_0_0j0
  · exact n3376_0_0j1
  · exact n3376_0_0j2
  · exact n3376_0_0j3
  · exact n3376_0_0j4
  · exact n3376_0_0j5
  · exact n3376_0_0j6
  · exact n3376_0_0j7
  · exact n3376_0_0j8
  · exact n3376_0_0j9
  · exact n3376_0_0j10
private theorem n3377_0_0j0 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t0
private theorem n3377_0_0j1 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t1
private theorem n3377_0_0j2 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t2
private theorem n3377_0_0j3 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t3
private theorem n3377_0_0j5 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t5
private theorem n3377_0_0j6 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3377_0_0v (fun _ => activeSpan125) n3377_0_0t6
private theorem n3377_0_0j7 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t7
private theorem n3377_0_0j8 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t8
private theorem n3377_0_0j9 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3377_0_0v (by simp) n3377_0_0t9
private theorem n3377_0_0j4 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3377_valid endpointValue3378_valid endpointPass3377_4
private theorem n3377_0_0j10 : SpanFeatureComponent (atomOwner ⟨3377,by decide⟩) 125 (⟨142225249,226492416,by decide,by decide⟩ : ℚ) (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3377_valid endpointValue3378_valid endpointPass3377_10
theorem atomReplay3377 : Numerics.SpanFeatureBounds (atomOwner ⟨3377,by decide⟩) (atomSpan ⟨3377,by decide⟩) (atomLeft ⟨3377,by decide⟩) (atomRight ⟨3377,by decide⟩) := by
  have hs : atomSpan ⟨3377,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3377,by decide⟩ = (⟨142225249,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3377,by decide⟩ = (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3377_0_0j0
  · exact n3377_0_0j1
  · exact n3377_0_0j2
  · exact n3377_0_0j3
  · exact n3377_0_0j4
  · exact n3377_0_0j5
  · exact n3377_0_0j6
  · exact n3377_0_0j7
  · exact n3377_0_0j8
  · exact n3377_0_0j9
  · exact n3377_0_0j10
private theorem n3378_0_0j0 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t0
private theorem n3378_0_0j1 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t1
private theorem n3378_0_0j2 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t2
private theorem n3378_0_0j3 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t3
private theorem n3378_0_0j5 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t5
private theorem n3378_0_0j6 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3378_0_0v (fun _ => activeSpan125) n3378_0_0t6
private theorem n3378_0_0j7 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t7
private theorem n3378_0_0j8 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t8
private theorem n3378_0_0j9 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3378_0_0v (by simp) n3378_0_0t9
private theorem n3378_0_0j4 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3378_valid endpointValue3379_valid endpointPass3378_4
private theorem n3378_0_0j10 : SpanFeatureComponent (atomOwner ⟨3378,by decide⟩) 125 (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) (⟨51443,81920,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3378_valid endpointValue3379_valid endpointPass3378_10
theorem atomReplay3378 : Numerics.SpanFeatureBounds (atomOwner ⟨3378,by decide⟩) (atomSpan ⟨3378,by decide⟩) (atomLeft ⟨3378,by decide⟩) (atomRight ⟨3378,by decide⟩) := by
  have hs : atomSpan ⟨3378,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3378,by decide⟩ = (⟨28445485681,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3378,by decide⟩ = (⟨51443,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3378_0_0j0
  · exact n3378_0_0j1
  · exact n3378_0_0j2
  · exact n3378_0_0j3
  · exact n3378_0_0j4
  · exact n3378_0_0j5
  · exact n3378_0_0j6
  · exact n3378_0_0j7
  · exact n3378_0_0j8
  · exact n3378_0_0j9
  · exact n3378_0_0j10
private theorem n3379_0_0j0 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t0
private theorem n3379_0_0j1 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t1
private theorem n3379_0_0j2 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t2
private theorem n3379_0_0j3 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t3
private theorem n3379_0_0j5 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t5
private theorem n3379_0_0j6 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3379_0_0v (fun _ => activeSpan125) n3379_0_0t6
private theorem n3379_0_0j7 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t7
private theorem n3379_0_0j8 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t8
private theorem n3379_0_0j9 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3379_0_0v (by simp) n3379_0_0t9
private theorem n3379_0_0j4 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3379_valid endpointValue3380_valid endpointPass3379_4
private theorem n3379_0_0j10 : SpanFeatureComponent (atomOwner ⟨3379,by decide⟩) 125 (⟨51443,81920,by decide,by decide⟩ : ℚ) (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3379_valid endpointValue3380_valid endpointPass3379_10
theorem atomReplay3379 : Numerics.SpanFeatureBounds (atomOwner ⟨3379,by decide⟩) (atomSpan ⟨3379,by decide⟩) (atomLeft ⟨3379,by decide⟩) (atomRight ⟨3379,by decide⟩) := by
  have hs : atomSpan ⟨3379,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3379,by decide⟩ = (⟨51443,81920,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3379,by decide⟩ = (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3379_0_0j0
  · exact n3379_0_0j1
  · exact n3379_0_0j2
  · exact n3379_0_0j3
  · exact n3379_0_0j4
  · exact n3379_0_0j5
  · exact n3379_0_0j6
  · exact n3379_0_0j7
  · exact n3379_0_0j8
  · exact n3379_0_0j9
  · exact n3379_0_0j10
private theorem n3380_0_0j0 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t0
private theorem n3380_0_0j1 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t1
private theorem n3380_0_0j2 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t2
private theorem n3380_0_0j3 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t3
private theorem n3380_0_0j5 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t5
private theorem n3380_0_0j6 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3380_0_0v (fun _ => activeSpan125) n3380_0_0t6
private theorem n3380_0_0j7 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t7
private theorem n3380_0_0j8 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t8
private theorem n3380_0_0j9 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3380_0_0v (by simp) n3380_0_0t9
private theorem n3380_0_0j4 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3380_valid endpointValue3381_valid endpointPass3380_4
private theorem n3380_0_0j10 : SpanFeatureComponent (atomOwner ⟨3380,by decide⟩) 125 (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3380_valid endpointValue3381_valid endpointPass3380_10
theorem atomReplay3380 : Numerics.SpanFeatureBounds (atomOwner ⟨3380,by decide⟩) (atomSpan ⟨3380,by decide⟩) (atomLeft ⟨3380,by decide⟩) (atomRight ⟨3380,by decide⟩) := by
  have hs : atomSpan ⟨3380,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3380,by decide⟩ = (⟨28446356591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3380,by decide⟩ = (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3380_0_0j0
  · exact n3380_0_0j1
  · exact n3380_0_0j2
  · exact n3380_0_0j3
  · exact n3380_0_0j4
  · exact n3380_0_0j5
  · exact n3380_0_0j6
  · exact n3380_0_0j7
  · exact n3380_0_0j8
  · exact n3380_0_0j9
  · exact n3380_0_0j10
private theorem n3381_0_0j0 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t0
private theorem n3381_0_0j1 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t1
private theorem n3381_0_0j2 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t2
private theorem n3381_0_0j3 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t3
private theorem n3381_0_0j5 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t5
private theorem n3381_0_0j6 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3381_0_0v (fun _ => activeSpan125) n3381_0_0t6
private theorem n3381_0_0j7 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t7
private theorem n3381_0_0j8 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t8
private theorem n3381_0_0j9 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3381_0_0v (by simp) n3381_0_0t9
private theorem n3381_0_0j4 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3381_valid endpointValue3382_valid endpointPass3381_4
private theorem n3381_0_0j10 : SpanFeatureComponent (atomOwner ⟨3381,by decide⟩) 125 (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) (⟨42144039,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3381_valid endpointValue3382_valid endpointPass3381_10
theorem atomReplay3381 : Numerics.SpanFeatureBounds (atomOwner ⟨3381,by decide⟩) (atomSpan ⟨3381,by decide⟩) (atomLeft ⟨3381,by decide⟩) (atomRight ⟨3381,by decide⟩) := by
  have hs : atomSpan ⟨3381,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3381,by decide⟩ = (⟨3555848951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3381,by decide⟩ = (⟨42144039,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3381_0_0j0
  · exact n3381_0_0j1
  · exact n3381_0_0j2
  · exact n3381_0_0j3
  · exact n3381_0_0j4
  · exact n3381_0_0j5
  · exact n3381_0_0j6
  · exact n3381_0_0j7
  · exact n3381_0_0j8
  · exact n3381_0_0j9
  · exact n3381_0_0j10
private theorem n3382_0_0j0 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t0
private theorem n3382_0_0j1 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t1
private theorem n3382_0_0j2 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t2
private theorem n3382_0_0j3 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t3
private theorem n3382_0_0j5 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t5
private theorem n3382_0_0j6 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3382_0_0v (fun _ => activeSpan125) n3382_0_0t6
private theorem n3382_0_0j7 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t7
private theorem n3382_0_0j8 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t8
private theorem n3382_0_0j9 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3382_0_0v (by simp) n3382_0_0t9
private theorem n3382_0_0j4 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3382_valid endpointValue3383_valid endpointPass3382_4
private theorem n3382_0_0j10 : SpanFeatureComponent (atomOwner ⟨3382,by decide⟩) 125 (⟨42144039,67108864,by decide,by decide⟩ : ℚ) (⟨444494699,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3382_valid endpointValue3383_valid endpointPass3382_10
theorem atomReplay3382 : Numerics.SpanFeatureBounds (atomOwner ⟨3382,by decide⟩) (atomSpan ⟨3382,by decide⟩) (atomLeft ⟨3382,by decide⟩) (atomRight ⟨3382,by decide⟩) := by
  have hs : atomSpan ⟨3382,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3382,by decide⟩ = (⟨42144039,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3382,by decide⟩ = (⟨444494699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3382_0_0j0
  · exact n3382_0_0j1
  · exact n3382_0_0j2
  · exact n3382_0_0j3
  · exact n3382_0_0j4
  · exact n3382_0_0j5
  · exact n3382_0_0j6
  · exact n3382_0_0j7
  · exact n3382_0_0j8
  · exact n3382_0_0j9
  · exact n3382_0_0j10
private theorem n3383_0_0j0 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t0
private theorem n3383_0_0j1 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t1
private theorem n3383_0_0j2 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t2
private theorem n3383_0_0j3 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t3
private theorem n3383_0_0j5 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t5
private theorem n3383_0_0j6 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3383_0_0v (fun _ => activeSpan125) n3383_0_0t6
private theorem n3383_0_0j7 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t7
private theorem n3383_0_0j8 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t8
private theorem n3383_0_0j9 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3383_0_0v (by simp) n3383_0_0t9
private theorem n3383_0_0j4 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3383_valid endpointValue3384_valid endpointPass3383_4
private theorem n3383_0_0j10 : SpanFeatureComponent (atomOwner ⟨3383,by decide⟩) 125 (⟨444494699,707788800,by decide,by decide⟩ : ℚ) (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3383_valid endpointValue3384_valid endpointPass3383_10
theorem atomReplay3383 : Numerics.SpanFeatureBounds (atomOwner ⟨3383,by decide⟩) (atomSpan ⟨3383,by decide⟩) (atomLeft ⟨3383,by decide⟩) (atomRight ⟨3383,by decide⟩) := by
  have hs : atomSpan ⟨3383,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3383,by decide⟩ = (⟨444494699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3383,by decide⟩ = (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3383_0_0j0
  · exact n3383_0_0j1
  · exact n3383_0_0j2
  · exact n3383_0_0j3
  · exact n3383_0_0j4
  · exact n3383_0_0j5
  · exact n3383_0_0j6
  · exact n3383_0_0j7
  · exact n3383_0_0j8
  · exact n3383_0_0j9
  · exact n3383_0_0j10
private theorem n3384_0_0j0 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t0
private theorem n3384_0_0j1 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t1
private theorem n3384_0_0j2 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t2
private theorem n3384_0_0j3 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t3
private theorem n3384_0_0j5 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t5
private theorem n3384_0_0j6 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3384_0_0v (fun _ => activeSpan125) n3384_0_0t6
private theorem n3384_0_0j7 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t7
private theorem n3384_0_0j8 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t8
private theorem n3384_0_0j9 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3384_0_0v (by simp) n3384_0_0t9
private theorem n3384_0_0j4 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3384_valid endpointValue3385_valid endpointPass3384_4
private theorem n3384_0_0j10 : SpanFeatureComponent (atomOwner ⟨3384,by decide⟩) 125 (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) (⟨131706151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3384_valid endpointValue3385_valid endpointPass3384_10
theorem atomReplay3384 : Numerics.SpanFeatureBounds (atomOwner ⟨3384,by decide⟩) (atomSpan ⟨3384,by decide⟩) (atomLeft ⟨3384,by decide⟩) (atomRight ⟨3384,by decide⟩) := by
  have hs : atomSpan ⟨3384,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3384,by decide⟩ = (⟨5689618967,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3384,by decide⟩ = (⟨131706151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3384_0_0j0
  · exact n3384_0_0j1
  · exact n3384_0_0j2
  · exact n3384_0_0j3
  · exact n3384_0_0j4
  · exact n3384_0_0j5
  · exact n3384_0_0j6
  · exact n3384_0_0j7
  · exact n3384_0_0j8
  · exact n3384_0_0j9
  · exact n3384_0_0j10
private theorem n3385_0_0j0 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t0
private theorem n3385_0_0j1 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t1
private theorem n3385_0_0j2 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t2
private theorem n3385_0_0j3 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t3
private theorem n3385_0_0j5 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t5
private theorem n3385_0_0j6 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3385_0_0v (fun _ => activeSpan125) n3385_0_0t6
private theorem n3385_0_0j7 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t7
private theorem n3385_0_0j8 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t8
private theorem n3385_0_0j9 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3385_0_0v (by simp) n3385_0_0t9
private theorem n3385_0_0j4 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3385_valid endpointValue3386_valid endpointPass3385_4
private theorem n3385_0_0j10 : SpanFeatureComponent (atomOwner ⟨3385,by decide⟩) 125 (⟨131706151,209715200,by decide,by decide⟩ : ℚ) (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3385_valid endpointValue3386_valid endpointPass3385_10
theorem atomReplay3385 : Numerics.SpanFeatureBounds (atomOwner ⟨3385,by decide⟩) (atomSpan ⟨3385,by decide⟩) (atomLeft ⟨3385,by decide⟩) (atomRight ⟨3385,by decide⟩) := by
  have hs : atomSpan ⟨3385,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3385,by decide⟩ = (⟨131706151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3385,by decide⟩ = (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3385_0_0j0
  · exact n3385_0_0j1
  · exact n3385_0_0j2
  · exact n3385_0_0j3
  · exact n3385_0_0j4
  · exact n3385_0_0j5
  · exact n3385_0_0j6
  · exact n3385_0_0j7
  · exact n3385_0_0j8
  · exact n3385_0_0j9
  · exact n3385_0_0j10
private theorem n3386_0_0j0 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t0
private theorem n3386_0_0j1 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t1
private theorem n3386_0_0j2 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t2
private theorem n3386_0_0j3 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t3
private theorem n3386_0_0j5 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t5
private theorem n3386_0_0j6 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3386_0_0v (fun _ => activeSpan125) n3386_0_0t6
private theorem n3386_0_0j7 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t7
private theorem n3386_0_0j8 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t8
private theorem n3386_0_0j9 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3386_0_0v (by simp) n3386_0_0t9
private theorem n3386_0_0j4 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3386_valid endpointValue3387_valid endpointPass3386_4
private theorem n3386_0_0j10 : SpanFeatureComponent (atomOwner ⟨3386,by decide⟩) 125 (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) (⟨2222609,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3386_valid endpointValue3387_valid endpointPass3386_10
theorem atomReplay3386 : Numerics.SpanFeatureBounds (atomOwner ⟨3386,by decide⟩) (atomSpan ⟨3386,by decide⟩) (atomLeft ⟨3386,by decide⟩) (atomRight ⟨3386,by decide⟩) := by
  have hs : atomSpan ⟨3386,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3386,by decide⟩ = (⟨28448962073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3386,by decide⟩ = (⟨2222609,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3386_0_0j0
  · exact n3386_0_0j1
  · exact n3386_0_0j2
  · exact n3386_0_0j3
  · exact n3386_0_0j4
  · exact n3386_0_0j5
  · exact n3386_0_0j6
  · exact n3386_0_0j7
  · exact n3386_0_0j8
  · exact n3386_0_0j9
  · exact n3386_0_0j10
private theorem n3387_0_0j0 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t0
private theorem n3387_0_0j1 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t1
private theorem n3387_0_0j2 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t2
private theorem n3387_0_0j3 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t3
private theorem n3387_0_0j5 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t5
private theorem n3387_0_0j6 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3387_0_0v (fun _ => activeSpan125) n3387_0_0t6
private theorem n3387_0_0j7 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t7
private theorem n3387_0_0j8 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t8
private theorem n3387_0_0j9 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3387_0_0v (by simp) n3387_0_0t9
private theorem n3387_0_0j4 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3387_valid endpointValue3388_valid endpointPass3387_4
private theorem n3387_0_0j10 : SpanFeatureComponent (atomOwner ⟨3387,by decide⟩) 125 (⟨2222609,3538944,by decide,by decide⟩ : ℚ) (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3387_valid endpointValue3388_valid endpointPass3387_10
theorem atomReplay3387 : Numerics.SpanFeatureBounds (atomOwner ⟨3387,by decide⟩) (atomSpan ⟨3387,by decide⟩) (atomLeft ⟨3387,by decide⟩) (atomRight ⟨3387,by decide⟩) := by
  have hs : atomSpan ⟨3387,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3387,by decide⟩ = (⟨2222609,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3387,by decide⟩ = (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3387_0_0j0
  · exact n3387_0_0j1
  · exact n3387_0_0j2
  · exact n3387_0_0j3
  · exact n3387_0_0j4
  · exact n3387_0_0j5
  · exact n3387_0_0j6
  · exact n3387_0_0j7
  · exact n3387_0_0j8
  · exact n3387_0_0j9
  · exact n3387_0_0j10
private theorem n3388_0_0j0 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t0
private theorem n3388_0_0j1 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t1
private theorem n3388_0_0j2 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t2
private theorem n3388_0_0j3 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t3
private theorem n3388_0_0j5 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t5
private theorem n3388_0_0j6 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3388_0_0v (fun _ => activeSpan125) n3388_0_0t6
private theorem n3388_0_0j7 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t7
private theorem n3388_0_0j8 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t8
private theorem n3388_0_0j9 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3388_0_0v (by simp) n3388_0_0t9
private theorem n3388_0_0j4 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3388_valid endpointValue3389_valid endpointPass3388_4
private theorem n3388_0_0j10 : SpanFeatureComponent (atomOwner ⟨3388,by decide⟩) 125 (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3388_valid endpointValue3389_valid endpointPass3388_10
theorem atomReplay3388 : Numerics.SpanFeatureBounds (atomOwner ⟨3388,by decide⟩) (atomSpan ⟨3388,by decide⟩) (atomLeft ⟨3388,by decide⟩) (atomRight ⟨3388,by decide⟩) := by
  have hs : atomSpan ⟨3388,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3388,by decide⟩ = (⟨1053697333,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3388,by decide⟩ = (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3388_0_0j0
  · exact n3388_0_0j1
  · exact n3388_0_0j2
  · exact n3388_0_0j3
  · exact n3388_0_0j4
  · exact n3388_0_0j5
  · exact n3388_0_0j6
  · exact n3388_0_0j7
  · exact n3388_0_0j8
  · exact n3388_0_0j9
  · exact n3388_0_0j10
private theorem n3389_0_0j0 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t0
private theorem n3389_0_0j1 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t1
private theorem n3389_0_0j2 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t2
private theorem n3389_0_0j3 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t3
private theorem n3389_0_0j5 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t5
private theorem n3389_0_0j6 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3389_0_0v (fun _ => activeSpan125) n3389_0_0t6
private theorem n3389_0_0j7 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t7
private theorem n3389_0_0j8 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t8
private theorem n3389_0_0j9 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3389_0_0v (by simp) n3389_0_0t9
private theorem n3389_0_0j4 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3389_valid endpointValue3390_valid endpointPass3389_4
private theorem n3389_0_0j10 : SpanFeatureComponent (atomOwner ⟨3389,by decide⟩) 125 (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3389_valid endpointValue3390_valid endpointPass3389_10
theorem atomReplay3389 : Numerics.SpanFeatureBounds (atomOwner ⟨3389,by decide⟩) (atomSpan ⟨3389,by decide⟩) (atomLeft ⟨3389,by decide⟩) (atomRight ⟨3389,by decide⟩) := by
  have hs : atomSpan ⟨3389,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3389,by decide⟩ = (⟨711256511,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3389,by decide⟩ = (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3389_0_0j0
  · exact n3389_0_0j1
  · exact n3389_0_0j2
  · exact n3389_0_0j3
  · exact n3389_0_0j4
  · exact n3389_0_0j5
  · exact n3389_0_0j6
  · exact n3389_0_0j7
  · exact n3389_0_0j8
  · exact n3389_0_0j9
  · exact n3389_0_0j10
private theorem n3390_0_0j0 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t0
private theorem n3390_0_0j1 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t1
private theorem n3390_0_0j2 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t2
private theorem n3390_0_0j3 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t3
private theorem n3390_0_0j5 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t5
private theorem n3390_0_0j6 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3390_0_0v (fun _ => activeSpan125) n3390_0_0t6
private theorem n3390_0_0j7 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t7
private theorem n3390_0_0j8 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t8
private theorem n3390_0_0j9 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3390_0_0v (by simp) n3390_0_0t9
private theorem n3390_0_0j4 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3390_valid endpointValue3391_valid endpointPass3390_4
private theorem n3390_0_0j10 : SpanFeatureComponent (atomOwner ⟨3390,by decide⟩) 125 (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) (⟨16464771,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3390_valid endpointValue3391_valid endpointPass3390_10
theorem atomReplay3390 : Numerics.SpanFeatureBounds (atomOwner ⟨3390,by decide⟩) (atomSpan ⟨3390,by decide⟩) (atomLeft ⟨3390,by decide⟩) (atomRight ⟨3390,by decide⟩) := by
  have hs : atomSpan ⟨3390,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3390,by decide⟩ = (⟨28450692541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3390,by decide⟩ = (⟨16464771,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3390_0_0j0
  · exact n3390_0_0j1
  · exact n3390_0_0j2
  · exact n3390_0_0j3
  · exact n3390_0_0j4
  · exact n3390_0_0j5
  · exact n3390_0_0j6
  · exact n3390_0_0j7
  · exact n3390_0_0j8
  · exact n3390_0_0j9
  · exact n3390_0_0j10
private theorem n3391_0_0j0 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t0
private theorem n3391_0_0j1 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t1
private theorem n3391_0_0j2 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t2
private theorem n3391_0_0j3 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t3
private theorem n3391_0_0j5 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t5
private theorem n3391_0_0j6 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3391_0_0v (fun _ => activeSpan125) n3391_0_0t6
private theorem n3391_0_0j7 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t7
private theorem n3391_0_0j8 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t8
private theorem n3391_0_0j9 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3391_0_0v (by simp) n3391_0_0t9
private theorem n3391_0_0j4 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3391_valid endpointValue3392_valid endpointPass3391_4
private theorem n3391_0_0j10 : SpanFeatureComponent (atomOwner ⟨3391,by decide⟩) 125 (⟨16464771,26214400,by decide,by decide⟩ : ℚ) (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3391_valid endpointValue3392_valid endpointPass3391_10
theorem atomReplay3391 : Numerics.SpanFeatureBounds (atomOwner ⟨3391,by decide⟩) (atomSpan ⟨3391,by decide⟩) (atomLeft ⟨3391,by decide⟩) (atomRight ⟨3391,by decide⟩) := by
  have hs : atomSpan ⟨3391,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3391,by decide⟩ = (⟨16464771,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3391,by decide⟩ = (⟨1138062227,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3391_0_0j0
  · exact n3391_0_0j1
  · exact n3391_0_0j2
  · exact n3391_0_0j3
  · exact n3391_0_0j4
  · exact n3391_0_0j5
  · exact n3391_0_0j6
  · exact n3391_0_0j7
  · exact n3391_0_0j8
  · exact n3391_0_0j9
  · exact n3391_0_0j10

theorem replayPart105 : CoversIndices AtomReplayed 3360 3392 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3360 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3360
  · intro h
    exact atomReplay3361
  · intro h
    exact atomReplay3362
  · intro h
    exact atomReplay3363
  · intro h
    exact atomReplay3364
  · intro h
    exact atomReplay3365
  · intro h
    exact atomReplay3366
  · intro h
    exact atomReplay3367
  · intro h
    exact atomReplay3368
  · intro h
    exact atomReplay3369
  · intro h
    exact atomReplay3370
  · intro h
    exact atomReplay3371
  · intro h
    exact atomReplay3372
  · intro h
    exact atomReplay3373
  · intro h
    exact atomReplay3374
  · intro h
    exact atomReplay3375
  · intro h
    exact atomReplay3376
  · intro h
    exact atomReplay3377
  · intro h
    exact atomReplay3378
  · intro h
    exact atomReplay3379
  · intro h
    exact atomReplay3380
  · intro h
    exact atomReplay3381
  · intro h
    exact atomReplay3382
  · intro h
    exact atomReplay3383
  · intro h
    exact atomReplay3384
  · intro h
    exact atomReplay3385
  · intro h
    exact atomReplay3386
  · intro h
    exact atomReplay3387
  · intro h
    exact atomReplay3388
  · intro h
    exact atomReplay3389
  · intro h
    exact atomReplay3390
  · intro h
    exact atomReplay3391
end Frankl.CertificateFeature
