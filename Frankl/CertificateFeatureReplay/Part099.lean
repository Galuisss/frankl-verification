import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part099
import Frankl.CertificateFeatureReplay.Part097
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3168_0_0j0 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t0
private theorem n3168_0_0j1 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t1
private theorem n3168_0_0j2 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t2
private theorem n3168_0_0j3 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t3
private theorem n3168_0_0j5 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t5
private theorem n3168_0_0j6 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3168_0_0v (fun _ => activeSpan125) n3168_0_0t6
private theorem n3168_0_0j7 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t7
private theorem n3168_0_0j8 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t8
private theorem n3168_0_0j9 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3168_0_0v (by simp) n3168_0_0t9
private theorem n3168_0_0j4 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3168_valid endpointValue3169_valid endpointPass3168_4
private theorem n3168_0_0j10 : SpanFeatureComponent (atomOwner ⟨3168,by decide⟩) 125 (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) (⟨26256839,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3168_valid endpointValue3169_valid endpointPass3168_10
theorem atomReplay3168 : Numerics.SpanFeatureBounds (atomOwner ⟨3168,by decide⟩) (atomSpan ⟨3168,by decide⟩) (atomLeft ⟨3168,by decide⟩) (atomRight ⟨3168,by decide⟩) := by
  have hs : atomSpan ⟨3168,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3168,by decide⟩ = (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3168,by decide⟩ = (⟨26256839,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3168_0_0j0
  · exact n3168_0_0j1
  · exact n3168_0_0j2
  · exact n3168_0_0j3
  · exact n3168_0_0j4
  · exact n3168_0_0j5
  · exact n3168_0_0j6
  · exact n3168_0_0j7
  · exact n3168_0_0j8
  · exact n3168_0_0j9
  · exact n3168_0_0j10
private theorem n3169_0_0j0 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t0
private theorem n3169_0_0j1 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t1
private theorem n3169_0_0j2 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t2
private theorem n3169_0_0j3 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t3
private theorem n3169_0_0j5 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t5
private theorem n3169_0_0j6 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3169_0_0v (fun _ => activeSpan125) n3169_0_0t6
private theorem n3169_0_0j7 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t7
private theorem n3169_0_0j8 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t8
private theorem n3169_0_0j9 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3169_0_0v (by simp) n3169_0_0t9
private theorem n3169_0_0j4 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3169_valid endpointValue3170_valid endpointPass3169_4
private theorem n3169_0_0j10 : SpanFeatureComponent (atomOwner ⟨3169,by decide⟩) 125 (⟨26256839,41943040,by decide,by decide⟩ : ℚ) (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3169_valid endpointValue3170_valid endpointPass3169_10
theorem atomReplay3169 : Numerics.SpanFeatureBounds (atomOwner ⟨3169,by decide⟩) (atomSpan ⟨3169,by decide⟩) (atomLeft ⟨3169,by decide⟩) (atomRight ⟨3169,by decide⟩) := by
  have hs : atomSpan ⟨3169,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3169,by decide⟩ = (⟨26256839,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3169,by decide⟩ = (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3169_0_0j0
  · exact n3169_0_0j1
  · exact n3169_0_0j2
  · exact n3169_0_0j3
  · exact n3169_0_0j4
  · exact n3169_0_0j5
  · exact n3169_0_0j6
  · exact n3169_0_0j7
  · exact n3169_0_0j8
  · exact n3169_0_0j9
  · exact n3169_0_0j10
private theorem n3170_0_0j0 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t0
private theorem n3170_0_0j1 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t1
private theorem n3170_0_0j2 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t2
private theorem n3170_0_0j3 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t3
private theorem n3170_0_0j5 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t5
private theorem n3170_0_0j6 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3170_0_0v (fun _ => activeSpan125) n3170_0_0t6
private theorem n3170_0_0j7 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t7
private theorem n3170_0_0j8 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t8
private theorem n3170_0_0j9 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3170_0_0v (by simp) n3170_0_0t9
private theorem n3170_0_0j4 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3170_valid endpointValue3171_valid endpointPass3170_4
private theorem n3170_0_0j10 : SpanFeatureComponent (atomOwner ⟨3170,by decide⟩) 125 (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) (⟨865421,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3170_valid endpointValue3171_valid endpointPass3170_10
theorem atomReplay3170 : Numerics.SpanFeatureBounds (atomOwner ⟨3170,by decide⟩) (atomSpan ⟨3170,by decide⟩) (atomLeft ⟨3170,by decide⟩) (atomRight ⟨3170,by decide⟩) := by
  have hs : atomSpan ⟨3170,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3170,by decide⟩ = (⟨28357750241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3170,by decide⟩ = (⟨865421,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3170_0_0j0
  · exact n3170_0_0j1
  · exact n3170_0_0j2
  · exact n3170_0_0j3
  · exact n3170_0_0j4
  · exact n3170_0_0j5
  · exact n3170_0_0j6
  · exact n3170_0_0j7
  · exact n3170_0_0j8
  · exact n3170_0_0j9
  · exact n3170_0_0j10
private theorem n3171_0_0j0 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t0
private theorem n3171_0_0j1 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t1
private theorem n3171_0_0j2 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t2
private theorem n3171_0_0j3 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t3
private theorem n3171_0_0j5 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t5
private theorem n3171_0_0j6 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3171_0_0v (fun _ => activeSpan125) n3171_0_0t6
private theorem n3171_0_0j7 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t7
private theorem n3171_0_0j8 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t8
private theorem n3171_0_0j9 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3171_0_0v (by simp) n3171_0_0t9
private theorem n3171_0_0j4 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3171_valid endpointValue3172_valid endpointPass3171_4
private theorem n3171_0_0j10 : SpanFeatureComponent (atomOwner ⟨3171,by decide⟩) 125 (⟨865421,1382400,by decide,by decide⟩ : ℚ) (⟨42012565,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3171_valid endpointValue3172_valid endpointPass3171_10
theorem atomReplay3171 : Numerics.SpanFeatureBounds (atomOwner ⟨3171,by decide⟩) (atomSpan ⟨3171,by decide⟩) (atomLeft ⟨3171,by decide⟩) (atomRight ⟨3171,by decide⟩) := by
  have hs : atomSpan ⟨3171,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3171,by decide⟩ = (⟨865421,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3171,by decide⟩ = (⟨42012565,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3171_0_0j0
  · exact n3171_0_0j1
  · exact n3171_0_0j2
  · exact n3171_0_0j3
  · exact n3171_0_0j4
  · exact n3171_0_0j5
  · exact n3171_0_0j6
  · exact n3171_0_0j7
  · exact n3171_0_0j8
  · exact n3171_0_0j9
  · exact n3171_0_0j10
private theorem n3172_0_0j0 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t0
private theorem n3172_0_0j1 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t1
private theorem n3172_0_0j2 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t2
private theorem n3172_0_0j3 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t3
private theorem n3172_0_0j5 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t5
private theorem n3172_0_0j6 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3172_0_0v (fun _ => activeSpan125) n3172_0_0t6
private theorem n3172_0_0j7 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t7
private theorem n3172_0_0j8 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t8
private theorem n3172_0_0j9 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3172_0_0v (by simp) n3172_0_0t9
private theorem n3172_0_0j4 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3172_valid endpointValue3173_valid endpointPass3172_4
private theorem n3172_0_0j10 : SpanFeatureComponent (atomOwner ⟨3172,by decide⟩) 125 (⟨42012565,67108864,by decide,by decide⟩ : ℚ) (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3172_valid endpointValue3173_valid endpointPass3172_10
theorem atomReplay3172 : Numerics.SpanFeatureBounds (atomOwner ⟨3172,by decide⟩) (atomSpan ⟨3172,by decide⟩) (atomLeft ⟨3172,by decide⟩) (atomRight ⟨3172,by decide⟩) := by
  have hs : atomSpan ⟨3172,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3172,by decide⟩ = (⟨42012565,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3172,by decide⟩ = (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3172_0_0j0
  · exact n3172_0_0j1
  · exact n3172_0_0j2
  · exact n3172_0_0j3
  · exact n3172_0_0j4
  · exact n3172_0_0j5
  · exact n3172_0_0j6
  · exact n3172_0_0j7
  · exact n3172_0_0j8
  · exact n3172_0_0j9
  · exact n3172_0_0j10
private theorem n3173_0_0j0 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t0
private theorem n3173_0_0j1 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t1
private theorem n3173_0_0j2 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t2
private theorem n3173_0_0j3 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t3
private theorem n3173_0_0j5 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t5
private theorem n3173_0_0j6 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3173_0_0v (fun _ => activeSpan125) n3173_0_0t6
private theorem n3173_0_0j7 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t7
private theorem n3173_0_0j8 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t8
private theorem n3173_0_0j9 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3173_0_0v (by simp) n3173_0_0t9
private theorem n3173_0_0j4 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3173_valid endpointValue3174_valid endpointPass3173_4
private theorem n3173_0_0j10 : SpanFeatureComponent (atomOwner ⟨3173,by decide⟩) 125 (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3173_valid endpointValue3174_valid endpointPass3173_10
theorem atomReplay3173 : Numerics.SpanFeatureBounds (atomOwner ⟨3173,by decide⟩) (atomSpan ⟨3173,by decide⟩) (atomLeft ⟨3173,by decide⟩) (atomRight ⟨3173,by decide⟩) := by
  have hs : atomSpan ⟨3173,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3173,by decide⟩ = (⟨3544856047,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3173,by decide⟩ = (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3173_0_0j0
  · exact n3173_0_0j1
  · exact n3173_0_0j2
  · exact n3173_0_0j3
  · exact n3173_0_0j4
  · exact n3173_0_0j5
  · exact n3173_0_0j6
  · exact n3173_0_0j7
  · exact n3173_0_0j8
  · exact n3173_0_0j9
  · exact n3173_0_0j10
private theorem n3174_0_0j0 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t0
private theorem n3174_0_0j1 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t1
private theorem n3174_0_0j2 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t2
private theorem n3174_0_0j3 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t3
private theorem n3174_0_0j5 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t5
private theorem n3174_0_0j6 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3174_0_0v (fun _ => activeSpan125) n3174_0_0t6
private theorem n3174_0_0j7 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t7
private theorem n3174_0_0j8 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t8
private theorem n3174_0_0j9 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3174_0_0v (by simp) n3174_0_0t9
private theorem n3174_0_0j4 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3174_valid endpointValue3175_valid endpointPass3174_4
private theorem n3174_0_0j10 : SpanFeatureComponent (atomOwner ⟨3174,by decide⟩) 125 (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) (⟨16411797,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3174_valid endpointValue3175_valid endpointPass3174_10
theorem atomReplay3174 : Numerics.SpanFeatureBounds (atomOwner ⟨3174,by decide⟩) (atomSpan ⟨3174,by decide⟩) (atomLeft ⟨3174,by decide⟩) (atomRight ⟨3174,by decide⟩) := by
  have hs : atomSpan ⟨3174,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3174,by decide⟩ = (⟨1134368653,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3174,by decide⟩ = (⟨16411797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3174_0_0j0
  · exact n3174_0_0j1
  · exact n3174_0_0j2
  · exact n3174_0_0j3
  · exact n3174_0_0j4
  · exact n3174_0_0j5
  · exact n3174_0_0j6
  · exact n3174_0_0j7
  · exact n3174_0_0j8
  · exact n3174_0_0j9
  · exact n3174_0_0j10
private theorem n3175_0_0j0 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t0
private theorem n3175_0_0j1 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t1
private theorem n3175_0_0j2 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t2
private theorem n3175_0_0j3 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t3
private theorem n3175_0_0j5 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t5
private theorem n3175_0_0j6 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3175_0_0v (fun _ => activeSpan125) n3175_0_0t6
private theorem n3175_0_0j7 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t7
private theorem n3175_0_0j8 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t8
private theorem n3175_0_0j9 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3175_0_0v (by simp) n3175_0_0t9
private theorem n3175_0_0j4 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3175_valid endpointValue3176_valid endpointPass3175_4
private theorem n3175_0_0j10 : SpanFeatureComponent (atomOwner ⟨3175,by decide⟩) 125 (⟨16411797,26214400,by decide,by decide⟩ : ℚ) (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3175_valid endpointValue3176_valid endpointPass3175_10
theorem atomReplay3175 : Numerics.SpanFeatureBounds (atomOwner ⟨3175,by decide⟩) (atomSpan ⟨3175,by decide⟩) (atomLeft ⟨3175,by decide⟩) (atomRight ⟨3175,by decide⟩) := by
  have hs : atomSpan ⟨3175,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3175,by decide⟩ = (⟨16411797,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3175,by decide⟩ = (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3175_0_0j0
  · exact n3175_0_0j1
  · exact n3175_0_0j2
  · exact n3175_0_0j3
  · exact n3175_0_0j4
  · exact n3175_0_0j5
  · exact n3175_0_0j6
  · exact n3175_0_0j7
  · exact n3175_0_0j8
  · exact n3175_0_0j9
  · exact n3175_0_0j10
private theorem n3176_0_0j0 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t0
private theorem n3176_0_0j1 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t1
private theorem n3176_0_0j2 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t2
private theorem n3176_0_0j3 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t3
private theorem n3176_0_0j5 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t5
private theorem n3176_0_0j6 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3176_0_0v (fun _ => activeSpan125) n3176_0_0t6
private theorem n3176_0_0j7 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t7
private theorem n3176_0_0j8 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t8
private theorem n3176_0_0j9 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3176_0_0v (by simp) n3176_0_0t9
private theorem n3176_0_0j4 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3176_valid endpointValue3177_valid endpointPass3176_4
private theorem n3176_0_0j10 : SpanFeatureComponent (atomOwner ⟨3176,by decide⟩) 125 (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) (⟨141801629,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3176_valid endpointValue3177_valid endpointPass3176_10
theorem atomReplay3176 : Numerics.SpanFeatureBounds (atomOwner ⟨3176,by decide⟩) (atomSpan ⟨3176,by decide⟩) (atomLeft ⟨3176,by decide⟩) (atomRight ⟨3176,by decide⟩) := by
  have hs : atomSpan ⟨3176,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3176,by decide⟩ = (⟨28359955043,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3176,by decide⟩ = (⟨141801629,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3176_0_0j0
  · exact n3176_0_0j1
  · exact n3176_0_0j2
  · exact n3176_0_0j3
  · exact n3176_0_0j4
  · exact n3176_0_0j5
  · exact n3176_0_0j6
  · exact n3176_0_0j7
  · exact n3176_0_0j8
  · exact n3176_0_0j9
  · exact n3176_0_0j10
private theorem n3177_0_0j0 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t0
private theorem n3177_0_0j1 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t1
private theorem n3177_0_0j2 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t2
private theorem n3177_0_0j3 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t3
private theorem n3177_0_0j5 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t5
private theorem n3177_0_0j6 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3177_0_0v (fun _ => activeSpan125) n3177_0_0t6
private theorem n3177_0_0j7 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t7
private theorem n3177_0_0j8 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t8
private theorem n3177_0_0j9 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3177_0_0v (by simp) n3177_0_0t9
private theorem n3177_0_0j4 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3177_valid endpointValue3178_valid endpointPass3177_4
private theorem n3177_0_0j10 : SpanFeatureComponent (atomOwner ⟨3177,by decide⟩) 125 (⟨141801629,226492416,by decide,by decide⟩ : ℚ) (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3177_valid endpointValue3178_valid endpointPass3177_10
theorem atomReplay3177 : Numerics.SpanFeatureBounds (atomOwner ⟨3177,by decide⟩) (atomSpan ⟨3177,by decide⟩) (atomLeft ⟨3177,by decide⟩) (atomRight ⟨3177,by decide⟩) := by
  have hs : atomSpan ⟨3177,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3177,by decide⟩ = (⟨141801629,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3177,by decide⟩ = (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3177_0_0j0
  · exact n3177_0_0j1
  · exact n3177_0_0j2
  · exact n3177_0_0j3
  · exact n3177_0_0j4
  · exact n3177_0_0j5
  · exact n3177_0_0j6
  · exact n3177_0_0j7
  · exact n3177_0_0j8
  · exact n3177_0_0j9
  · exact n3177_0_0j10
private theorem n3178_0_0j0 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t0
private theorem n3178_0_0j1 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t1
private theorem n3178_0_0j2 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t2
private theorem n3178_0_0j3 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t3
private theorem n3178_0_0j5 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t5
private theorem n3178_0_0j6 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3178_0_0v (fun _ => activeSpan125) n3178_0_0t6
private theorem n3178_0_0j7 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t7
private theorem n3178_0_0j8 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t8
private theorem n3178_0_0j9 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3178_0_0v (by simp) n3178_0_0t9
private theorem n3178_0_0j4 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3178_valid endpointValue3179_valid endpointPass3178_4
private theorem n3178_0_0j10 : SpanFeatureComponent (atomOwner ⟨3178,by decide⟩) 125 (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) (⟨11078543,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3178_valid endpointValue3179_valid endpointPass3178_10
theorem atomReplay3178 : Numerics.SpanFeatureBounds (atomOwner ⟨3178,by decide⟩) (atomSpan ⟨3178,by decide⟩) (atomLeft ⟨3178,by decide⟩) (atomRight ⟨3178,by decide⟩) := by
  have hs : atomSpan ⟨3178,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3178,by decide⟩ = (⟨1050396203,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3178,by decide⟩ = (⟨11078543,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3178_0_0j0
  · exact n3178_0_0j1
  · exact n3178_0_0j2
  · exact n3178_0_0j3
  · exact n3178_0_0j4
  · exact n3178_0_0j5
  · exact n3178_0_0j6
  · exact n3178_0_0j7
  · exact n3178_0_0j8
  · exact n3178_0_0j9
  · exact n3178_0_0j10
private theorem n3179_0_0j0 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t0
private theorem n3179_0_0j1 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t1
private theorem n3179_0_0j2 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t2
private theorem n3179_0_0j3 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t3
private theorem n3179_0_0j5 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t5
private theorem n3179_0_0j6 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3179_0_0v (fun _ => activeSpan125) n3179_0_0t6
private theorem n3179_0_0j7 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t7
private theorem n3179_0_0j8 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t8
private theorem n3179_0_0j9 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3179_0_0v (by simp) n3179_0_0t9
private theorem n3179_0_0j4 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3179_valid endpointValue3180_valid endpointPass3179_4
private theorem n3179_0_0j10 : SpanFeatureComponent (atomOwner ⟨3179,by decide⟩) 125 (⟨11078543,17694720,by decide,by decide⟩ : ℚ) (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3179_valid endpointValue3180_valid endpointPass3179_10
theorem atomReplay3179 : Numerics.SpanFeatureBounds (atomOwner ⟨3179,by decide⟩) (atomSpan ⟨3179,by decide⟩) (atomLeft ⟨3179,by decide⟩) (atomRight ⟨3179,by decide⟩) := by
  have hs : atomSpan ⟨3179,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3179,by decide⟩ = (⟨11078543,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3179,by decide⟩ = (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3179_0_0j0
  · exact n3179_0_0j1
  · exact n3179_0_0j2
  · exact n3179_0_0j3
  · exact n3179_0_0j4
  · exact n3179_0_0j5
  · exact n3179_0_0j6
  · exact n3179_0_0j7
  · exact n3179_0_0j8
  · exact n3179_0_0j9
  · exact n3179_0_0j10
private theorem n3180_0_0j0 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t0
private theorem n3180_0_0j1 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t1
private theorem n3180_0_0j2 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t2
private theorem n3180_0_0j3 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t3
private theorem n3180_0_0j5 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t5
private theorem n3180_0_0j6 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3180_0_0v (fun _ => activeSpan125) n3180_0_0t6
private theorem n3180_0_0j7 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t7
private theorem n3180_0_0j8 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t8
private theorem n3180_0_0j9 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3180_0_0v (by simp) n3180_0_0t9
private theorem n3180_0_0j4 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3180_valid endpointValue3181_valid endpointPass3180_4
private theorem n3180_0_0j10 : SpanFeatureComponent (atomOwner ⟨3180,by decide⟩) 125 (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) (⟨131304713,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3180_valid endpointValue3181_valid endpointPass3180_10
theorem atomReplay3180 : Numerics.SpanFeatureBounds (atomOwner ⟨3180,by decide⟩) (atomSpan ⟨3180,by decide⟩) (atomLeft ⟨3180,by decide⟩) (atomRight ⟨3180,by decide⟩) := by
  have hs : atomSpan ⟨3180,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3180,by decide⟩ = (⟨28361443591,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3180,by decide⟩ = (⟨131304713,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3180_0_0j0
  · exact n3180_0_0j1
  · exact n3180_0_0j2
  · exact n3180_0_0j3
  · exact n3180_0_0j4
  · exact n3180_0_0j5
  · exact n3180_0_0j6
  · exact n3180_0_0j7
  · exact n3180_0_0j8
  · exact n3180_0_0j9
  · exact n3180_0_0j10
private theorem n3181_0_0j0 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t0
private theorem n3181_0_0j1 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t1
private theorem n3181_0_0j2 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t2
private theorem n3181_0_0j3 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t3
private theorem n3181_0_0j5 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t5
private theorem n3181_0_0j6 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3181_0_0v (fun _ => activeSpan125) n3181_0_0t6
private theorem n3181_0_0j7 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t7
private theorem n3181_0_0j8 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t8
private theorem n3181_0_0j9 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3181_0_0v (by simp) n3181_0_0t9
private theorem n3181_0_0j4 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3181_valid endpointValue3182_valid endpointPass3181_4
private theorem n3181_0_0j10 : SpanFeatureComponent (atomOwner ⟨3181,by decide⟩) 125 (⟨131304713,209715200,by decide,by decide⟩ : ℚ) (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3181_valid endpointValue3182_valid endpointPass3181_10
theorem atomReplay3181 : Numerics.SpanFeatureBounds (atomOwner ⟨3181,by decide⟩) (atomSpan ⟨3181,by decide⟩) (atomLeft ⟨3181,by decide⟩) (atomRight ⟨3181,by decide⟩) := by
  have hs : atomSpan ⟨3181,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3181,by decide⟩ = (⟨131304713,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3181,by decide⟩ = (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3181_0_0j0
  · exact n3181_0_0j1
  · exact n3181_0_0j2
  · exact n3181_0_0j3
  · exact n3181_0_0j4
  · exact n3181_0_0j5
  · exact n3181_0_0j6
  · exact n3181_0_0j7
  · exact n3181_0_0j8
  · exact n3181_0_0j9
  · exact n3181_0_0j10
private theorem n3182_0_0j0 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t0
private theorem n3182_0_0j1 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t1
private theorem n3182_0_0j2 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t2
private theorem n3182_0_0j3 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t3
private theorem n3182_0_0j5 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t5
private theorem n3182_0_0j6 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3182_0_0v (fun _ => activeSpan125) n3182_0_0t6
private theorem n3182_0_0j7 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t7
private theorem n3182_0_0j8 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t8
private theorem n3182_0_0j9 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3182_0_0v (by simp) n3182_0_0t9
private theorem n3182_0_0j4 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3182_valid endpointValue3183_valid endpointPass3182_4
private theorem n3182_0_0j10 : SpanFeatureComponent (atomOwner ⟨3182,by decide⟩) 125 (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) (⟨443165149,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3182_valid endpointValue3183_valid endpointPass3182_10
theorem atomReplay3182 : Numerics.SpanFeatureBounds (atomOwner ⟨3182,by decide⟩) (atomSpan ⟨3182,by decide⟩) (atomLeft ⟨3182,by decide⟩) (atomRight ⟨3182,by decide⟩) := by
  have hs : atomSpan ⟨3182,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3182,by decide⟩ = (⟨1134487733,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3182,by decide⟩ = (⟨443165149,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3182_0_0j0
  · exact n3182_0_0j1
  · exact n3182_0_0j2
  · exact n3182_0_0j3
  · exact n3182_0_0j4
  · exact n3182_0_0j5
  · exact n3182_0_0j6
  · exact n3182_0_0j7
  · exact n3182_0_0j8
  · exact n3182_0_0j9
  · exact n3182_0_0j10
private theorem n3183_0_0j0 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t0
private theorem n3183_0_0j1 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t1
private theorem n3183_0_0j2 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t2
private theorem n3183_0_0j3 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t3
private theorem n3183_0_0j5 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t5
private theorem n3183_0_0j6 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3183_0_0v (fun _ => activeSpan125) n3183_0_0t6
private theorem n3183_0_0j7 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t7
private theorem n3183_0_0j8 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t8
private theorem n3183_0_0j9 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3183_0_0v (by simp) n3183_0_0t9
private theorem n3183_0_0j4 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3183_valid endpointValue3184_valid endpointPass3183_4
private theorem n3183_0_0j10 : SpanFeatureComponent (atomOwner ⟨3183,by decide⟩) 125 (⟨443165149,707788800,by decide,by decide⟩ : ℚ) (⟨210095901,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3183_valid endpointValue3184_valid endpointPass3183_10
theorem atomReplay3183 : Numerics.SpanFeatureBounds (atomOwner ⟨3183,by decide⟩) (atomSpan ⟨3183,by decide⟩) (atomLeft ⟨3183,by decide⟩) (atomRight ⟨3183,by decide⟩) := by
  have hs : atomSpan ⟨3183,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3183,by decide⟩ = (⟨443165149,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3183,by decide⟩ = (⟨210095901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3183_0_0j0
  · exact n3183_0_0j1
  · exact n3183_0_0j2
  · exact n3183_0_0j3
  · exact n3183_0_0j4
  · exact n3183_0_0j5
  · exact n3183_0_0j6
  · exact n3183_0_0j7
  · exact n3183_0_0j8
  · exact n3183_0_0j9
  · exact n3183_0_0j10
private theorem n3184_0_0j0 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t0
private theorem n3184_0_0j1 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t1
private theorem n3184_0_0j2 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t2
private theorem n3184_0_0j3 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t3
private theorem n3184_0_0j5 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t5
private theorem n3184_0_0j6 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3184_0_0v (fun _ => activeSpan125) n3184_0_0t6
private theorem n3184_0_0j7 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t7
private theorem n3184_0_0j8 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t8
private theorem n3184_0_0j9 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3184_0_0v (by simp) n3184_0_0t9
private theorem n3184_0_0j4 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3184_valid endpointValue3185_valid endpointPass3184_4
private theorem n3184_0_0j10 : SpanFeatureComponent (atomOwner ⟨3184,by decide⟩) 125 (⟨210095901,335544320,by decide,by decide⟩ : ℚ) (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3184_valid endpointValue3185_valid endpointPass3184_10
theorem atomReplay3184 : Numerics.SpanFeatureBounds (atomOwner ⟨3184,by decide⟩) (atomSpan ⟨3184,by decide⟩) (atomLeft ⟨3184,by decide⟩) (atomRight ⟨3184,by decide⟩) := by
  have hs : atomSpan ⟨3184,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3184,by decide⟩ = (⟨210095901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3184,by decide⟩ = (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3184_0_0j0
  · exact n3184_0_0j1
  · exact n3184_0_0j2
  · exact n3184_0_0j3
  · exact n3184_0_0j4
  · exact n3184_0_0j5
  · exact n3184_0_0j6
  · exact n3184_0_0j7
  · exact n3184_0_0j8
  · exact n3184_0_0j9
  · exact n3184_0_0j10
private theorem n3185_0_0j0 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t0
private theorem n3185_0_0j1 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t1
private theorem n3185_0_0j2 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t2
private theorem n3185_0_0j3 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t3
private theorem n3185_0_0j5 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t5
private theorem n3185_0_0j6 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3185_0_0v (fun _ => activeSpan125) n3185_0_0t6
private theorem n3185_0_0j7 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t7
private theorem n3185_0_0j8 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t8
private theorem n3185_0_0j9 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3185_0_0v (by simp) n3185_0_0t9
private theorem n3185_0_0j4 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3185_valid endpointValue3186_valid endpointPass3185_4
private theorem n3185_0_0j10 : SpanFeatureComponent (atomOwner ⟨3185,by decide⟩) 125 (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3185_valid endpointValue3186_valid endpointPass3185_10
theorem atomReplay3185 : Numerics.SpanFeatureBounds (atomOwner ⟨3185,by decide⟩) (atomSpan ⟨3185,by decide⟩) (atomLeft ⟨3185,by decide⟩) (atomRight ⟨3185,by decide⟩) := by
  have hs : atomSpan ⟨3185,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3185,by decide⟩ = (⟨3545415577,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3185,by decide⟩ = (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3185_0_0j0
  · exact n3185_0_0j1
  · exact n3185_0_0j2
  · exact n3185_0_0j3
  · exact n3185_0_0j4
  · exact n3185_0_0j5
  · exact n3185_0_0j6
  · exact n3185_0_0j7
  · exact n3185_0_0j8
  · exact n3185_0_0j9
  · exact n3185_0_0j10
private theorem n3186_0_0j0 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t0
private theorem n3186_0_0j1 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t1
private theorem n3186_0_0j2 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t2
private theorem n3186_0_0j3 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t3
private theorem n3186_0_0j5 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t5
private theorem n3186_0_0j6 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3186_0_0v (fun _ => activeSpan125) n3186_0_0t6
private theorem n3186_0_0j7 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t7
private theorem n3186_0_0j8 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t8
private theorem n3186_0_0j9 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3186_0_0v (by simp) n3186_0_0t9
private theorem n3186_0_0j4 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3186_valid endpointValue3187_valid endpointPass3186_4
private theorem n3186_0_0j10 : SpanFeatureComponent (atomOwner ⟨3186,by decide⟩) 125 (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) (⟨10259,16384,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3186_valid endpointValue3187_valid endpointPass3186_10
theorem atomReplay3186 : Numerics.SpanFeatureBounds (atomOwner ⟨3186,by decide⟩) (atomSpan ⟨3186,by decide⟩) (atomLeft ⟨3186,by decide⟩) (atomRight ⟨3186,by decide⟩) := by
  have hs : atomSpan ⟨3186,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3186,by decide⟩ = (⟨28363703473,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3186,by decide⟩ = (⟨10259,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3186_0_0j0
  · exact n3186_0_0j1
  · exact n3186_0_0j2
  · exact n3186_0_0j3
  · exact n3186_0_0j4
  · exact n3186_0_0j5
  · exact n3186_0_0j6
  · exact n3186_0_0j7
  · exact n3186_0_0j8
  · exact n3186_0_0j9
  · exact n3186_0_0j10
private theorem n3187_0_0j0 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t0
private theorem n3187_0_0j1 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t1
private theorem n3187_0_0j2 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t2
private theorem n3187_0_0j3 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t3
private theorem n3187_0_0j5 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t5
private theorem n3187_0_0j6 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3187_0_0v (fun _ => activeSpan125) n3187_0_0t6
private theorem n3187_0_0j7 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t7
private theorem n3187_0_0j8 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t8
private theorem n3187_0_0j9 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3187_0_0v (by simp) n3187_0_0t9
private theorem n3187_0_0j4 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3187_valid endpointValue3188_valid endpointPass3187_4
private theorem n3187_0_0j10 : SpanFeatureComponent (atomOwner ⟨3187,by decide⟩) 125 (⟨10259,16384,by decide,by decide⟩ : ℚ) (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3187_valid endpointValue3188_valid endpointPass3187_10
theorem atomReplay3187 : Numerics.SpanFeatureBounds (atomOwner ⟨3187,by decide⟩) (atomSpan ⟨3187,by decide⟩) (atomLeft ⟨3187,by decide⟩) (atomRight ⟨3187,by decide⟩) := by
  have hs : atomSpan ⟨3187,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3187,by decide⟩ = (⟨10259,16384,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3187,by decide⟩ = (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3187_0_0j0
  · exact n3187_0_0j1
  · exact n3187_0_0j2
  · exact n3187_0_0j3
  · exact n3187_0_0j4
  · exact n3187_0_0j5
  · exact n3187_0_0j6
  · exact n3187_0_0j7
  · exact n3187_0_0j8
  · exact n3187_0_0j9
  · exact n3187_0_0j10
private theorem n3188_0_0j0 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t0
private theorem n3188_0_0j1 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t1
private theorem n3188_0_0j2 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t2
private theorem n3188_0_0j3 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t3
private theorem n3188_0_0j5 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t5
private theorem n3188_0_0j6 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3188_0_0v (fun _ => activeSpan125) n3188_0_0t6
private theorem n3188_0_0j7 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t7
private theorem n3188_0_0j8 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t8
private theorem n3188_0_0j9 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3188_0_0v (by simp) n3188_0_0t9
private theorem n3188_0_0j4 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3188_valid endpointValue3189_valid endpointPass3188_4
private theorem n3188_0_0j10 : SpanFeatureComponent (atomOwner ⟨3188,by decide⟩) 125 (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3188_valid endpointValue3189_valid endpointPass3188_10
theorem atomReplay3188 : Numerics.SpanFeatureBounds (atomOwner ⟨3188,by decide⟩) (atomSpan ⟨3188,by decide⟩) (atomLeft ⟨3188,by decide⟩) (atomRight ⟨3188,by decide⟩) := by
  have hs : atomSpan ⟨3188,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3188,by decide⟩ = (⟨28364463791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3188,by decide⟩ = (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3188_0_0j0
  · exact n3188_0_0j1
  · exact n3188_0_0j2
  · exact n3188_0_0j3
  · exact n3188_0_0j4
  · exact n3188_0_0j5
  · exact n3188_0_0j6
  · exact n3188_0_0j7
  · exact n3188_0_0j8
  · exact n3188_0_0j9
  · exact n3188_0_0j10
private theorem n3189_0_0j0 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t0
private theorem n3189_0_0j1 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t1
private theorem n3189_0_0j2 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t2
private theorem n3189_0_0j3 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t3
private theorem n3189_0_0j5 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t5
private theorem n3189_0_0j6 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3189_0_0v (fun _ => activeSpan125) n3189_0_0t6
private theorem n3189_0_0j7 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t7
private theorem n3189_0_0j8 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t8
private theorem n3189_0_0j9 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3189_0_0v (by simp) n3189_0_0t9
private theorem n3189_0_0j4 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3189_valid endpointValue3190_valid endpointPass3189_4
private theorem n3189_0_0j10 : SpanFeatureComponent (atomOwner ⟨3189,by decide⟩) 125 (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3189_valid endpointValue3190_valid endpointPass3189_10
theorem atomReplay3189 : Numerics.SpanFeatureBounds (atomOwner ⟨3189,by decide⟩) (atomSpan ⟨3189,by decide⟩) (atomLeft ⟨3189,by decide⟩) (atomRight ⟨3189,by decide⟩) := by
  have hs : atomSpan ⟨3189,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3189,by decide⟩ = (⟨709121131,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3189,by decide⟩ = (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3189_0_0j0
  · exact n3189_0_0j1
  · exact n3189_0_0j2
  · exact n3189_0_0j3
  · exact n3189_0_0j4
  · exact n3189_0_0j5
  · exact n3189_0_0j6
  · exact n3189_0_0j7
  · exact n3189_0_0j8
  · exact n3189_0_0j9
  · exact n3189_0_0j10
private theorem n3190_0_0j0 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t0
private theorem n3190_0_0j1 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t1
private theorem n3190_0_0j2 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t2
private theorem n3190_0_0j3 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t3
private theorem n3190_0_0j5 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t5
private theorem n3190_0_0j6 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3190_0_0v (fun _ => activeSpan125) n3190_0_0t6
private theorem n3190_0_0j7 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t7
private theorem n3190_0_0j8 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t8
private theorem n3190_0_0j9 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3190_0_0v (by simp) n3190_0_0t9
private theorem n3190_0_0j4 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3190_valid endpointValue3191_valid endpointPass3190_4
private theorem n3190_0_0j10 : SpanFeatureComponent (atomOwner ⟨3190,by decide⟩) 125 (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) (⟨443212667,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3190_valid endpointValue3191_valid endpointPass3190_10
theorem atomReplay3190 : Numerics.SpanFeatureBounds (atomOwner ⟨3190,by decide⟩) (atomSpan ⟨3190,by decide⟩) (atomLeft ⟨3190,by decide⟩) (atomRight ⟨3190,by decide⟩) := by
  have hs : atomSpan ⟨3190,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3190,by decide⟩ = (⟨1050563983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3190,by decide⟩ = (⟨443212667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3190_0_0j0
  · exact n3190_0_0j1
  · exact n3190_0_0j2
  · exact n3190_0_0j3
  · exact n3190_0_0j4
  · exact n3190_0_0j5
  · exact n3190_0_0j6
  · exact n3190_0_0j7
  · exact n3190_0_0j8
  · exact n3190_0_0j9
  · exact n3190_0_0j10
private theorem n3191_0_0j0 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t0
private theorem n3191_0_0j1 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t1
private theorem n3191_0_0j2 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t2
private theorem n3191_0_0j3 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t3
private theorem n3191_0_0j5 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t5
private theorem n3191_0_0j6 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3191_0_0v (fun _ => activeSpan125) n3191_0_0t6
private theorem n3191_0_0j7 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t7
private theorem n3191_0_0j8 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t8
private theorem n3191_0_0j9 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3191_0_0v (by simp) n3191_0_0t9
private theorem n3191_0_0j4 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3191_valid endpointValue3192_valid endpointPass3191_4
private theorem n3191_0_0j10 : SpanFeatureComponent (atomOwner ⟨3191,by decide⟩) 125 (⟨443212667,707788800,by decide,by decide⟩ : ℚ) (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3191_valid endpointValue3192_valid endpointPass3191_10
theorem atomReplay3191 : Numerics.SpanFeatureBounds (atomOwner ⟨3191,by decide⟩) (atomSpan ⟨3191,by decide⟩) (atomLeft ⟨3191,by decide⟩) (atomRight ⟨3191,by decide⟩) := by
  have hs : atomSpan ⟨3191,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3191,by decide⟩ = (⟨443212667,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3191,by decide⟩ = (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3191_0_0j0
  · exact n3191_0_0j1
  · exact n3191_0_0j2
  · exact n3191_0_0j3
  · exact n3191_0_0j4
  · exact n3191_0_0j5
  · exact n3191_0_0j6
  · exact n3191_0_0j7
  · exact n3191_0_0j8
  · exact n3191_0_0j9
  · exact n3191_0_0j10
private theorem n3192_0_0j0 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t0
private theorem n3192_0_0j1 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t1
private theorem n3192_0_0j2 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t2
private theorem n3192_0_0j3 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t3
private theorem n3192_0_0j5 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t5
private theorem n3192_0_0j6 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3192_0_0v (fun _ => activeSpan125) n3192_0_0t6
private theorem n3192_0_0j7 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t7
private theorem n3192_0_0j8 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t8
private theorem n3192_0_0j9 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3192_0_0v (by simp) n3192_0_0t9
private theorem n3192_0_0j4 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3192_valid endpointValue3193_valid endpointPass3192_4
private theorem n3192_0_0j10 : SpanFeatureComponent (atomOwner ⟨3192,by decide⟩) 125 (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) (⟨131325831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3192_valid endpointValue3193_valid endpointPass3192_10
theorem atomReplay3192 : Numerics.SpanFeatureBounds (atomOwner ⟨3192,by decide⟩) (atomSpan ⟨3192,by decide⟩) (atomLeft ⟨3192,by decide⟩) (atomRight ⟨3192,by decide⟩) := by
  have hs : atomSpan ⟨3192,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3192,by decide⟩ = (⟨1134639787,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3192,by decide⟩ = (⟨131325831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3192_0_0j0
  · exact n3192_0_0j1
  · exact n3192_0_0j2
  · exact n3192_0_0j3
  · exact n3192_0_0j4
  · exact n3192_0_0j5
  · exact n3192_0_0j6
  · exact n3192_0_0j7
  · exact n3192_0_0j8
  · exact n3192_0_0j9
  · exact n3192_0_0j10
private theorem n3193_0_0j0 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t0
private theorem n3193_0_0j1 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t1
private theorem n3193_0_0j2 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t2
private theorem n3193_0_0j3 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t3
private theorem n3193_0_0j5 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t5
private theorem n3193_0_0j6 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3193_0_0v (fun _ => activeSpan125) n3193_0_0t6
private theorem n3193_0_0j7 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t7
private theorem n3193_0_0j8 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t8
private theorem n3193_0_0j9 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3193_0_0v (by simp) n3193_0_0t9
private theorem n3193_0_0j4 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3193_valid endpointValue3194_valid endpointPass3193_4
private theorem n3193_0_0j10 : SpanFeatureComponent (atomOwner ⟨3193,by decide⟩) 125 (⟨131325831,209715200,by decide,by decide⟩ : ℚ) (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3193_valid endpointValue3194_valid endpointPass3193_10
theorem atomReplay3193 : Numerics.SpanFeatureBounds (atomOwner ⟨3193,by decide⟩) (atomSpan ⟨3193,by decide⟩) (atomLeft ⟨3193,by decide⟩) (atomRight ⟨3193,by decide⟩) := by
  have hs : atomSpan ⟨3193,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3193,by decide⟩ = (⟨131325831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3193,by decide⟩ = (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3193_0_0j0
  · exact n3193_0_0j1
  · exact n3193_0_0j2
  · exact n3193_0_0j3
  · exact n3193_0_0j4
  · exact n3193_0_0j5
  · exact n3193_0_0j6
  · exact n3193_0_0j7
  · exact n3193_0_0j8
  · exact n3193_0_0j9
  · exact n3193_0_0j10
private theorem n3194_0_0j0 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t0
private theorem n3194_0_0j1 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t1
private theorem n3194_0_0j2 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t2
private theorem n3194_0_0j3 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t3
private theorem n3194_0_0j5 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t5
private theorem n3194_0_0j6 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3194_0_0v (fun _ => activeSpan125) n3194_0_0t6
private theorem n3194_0_0j7 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t7
private theorem n3194_0_0j8 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t8
private theorem n3194_0_0j9 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3194_0_0v (by simp) n3194_0_0t9
private theorem n3194_0_0j4 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3194_valid endpointValue3195_valid endpointPass3194_4
private theorem n3194_0_0j10 : SpanFeatureComponent (atomOwner ⟨3194,by decide⟩) 125 (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) (⟨55404593,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3194_valid endpointValue3195_valid endpointPass3194_10
theorem atomReplay3194 : Numerics.SpanFeatureBounds (atomOwner ⟨3194,by decide⟩) (atomSpan ⟨3194,by decide⟩) (atomLeft ⟨3194,by decide⟩) (atomRight ⟨3194,by decide⟩) := by
  have hs : atomSpan ⟨3194,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3194,by decide⟩ = (⟨5673353029,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3194,by decide⟩ = (⟨55404593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3194_0_0j0
  · exact n3194_0_0j1
  · exact n3194_0_0j2
  · exact n3194_0_0j3
  · exact n3194_0_0j4
  · exact n3194_0_0j5
  · exact n3194_0_0j6
  · exact n3194_0_0j7
  · exact n3194_0_0j8
  · exact n3194_0_0j9
  · exact n3194_0_0j10
private theorem n3195_0_0j0 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t0
private theorem n3195_0_0j1 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t1
private theorem n3195_0_0j2 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t2
private theorem n3195_0_0j3 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t3
private theorem n3195_0_0j5 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t5
private theorem n3195_0_0j6 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3195_0_0v (fun _ => activeSpan125) n3195_0_0t6
private theorem n3195_0_0j7 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t7
private theorem n3195_0_0j8 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t8
private theorem n3195_0_0j9 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3195_0_0v (by simp) n3195_0_0t9
private theorem n3195_0_0j4 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3195_valid endpointValue3196_valid endpointPass3195_4
private theorem n3195_0_0j10 : SpanFeatureComponent (atomOwner ⟨3195,by decide⟩) 125 (⟨55404593,88473600,by decide,by decide⟩ : ℚ) (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3195_valid endpointValue3196_valid endpointPass3195_10
theorem atomReplay3195 : Numerics.SpanFeatureBounds (atomOwner ⟨3195,by decide⟩) (atomSpan ⟨3195,by decide⟩) (atomLeft ⟨3195,by decide⟩) (atomRight ⟨3195,by decide⟩) := by
  have hs : atomSpan ⟨3195,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3195,by decide⟩ = (⟨55404593,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3195,by decide⟩ = (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3195_0_0j0
  · exact n3195_0_0j1
  · exact n3195_0_0j2
  · exact n3195_0_0j3
  · exact n3195_0_0j4
  · exact n3195_0_0j5
  · exact n3195_0_0j6
  · exact n3195_0_0j7
  · exact n3195_0_0j8
  · exact n3195_0_0j9
  · exact n3195_0_0j10
private theorem n3196_0_0j0 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t0
private theorem n3196_0_0j1 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t1
private theorem n3196_0_0j2 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t2
private theorem n3196_0_0j3 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t3
private theorem n3196_0_0j5 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t5
private theorem n3196_0_0j6 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3196_0_0v (fun _ => activeSpan125) n3196_0_0t6
private theorem n3196_0_0j7 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t7
private theorem n3196_0_0j8 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t8
private theorem n3196_0_0j9 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3196_0_0v (by simp) n3196_0_0t9
private theorem n3196_0_0j4 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3196_valid endpointValue3197_valid endpointPass3196_4
private theorem n3196_0_0j10 : SpanFeatureComponent (atomOwner ⟨3196,by decide⟩) 125 (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) (⟨141839635,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3196_valid endpointValue3197_valid endpointPass3196_10
theorem atomReplay3196 : Numerics.SpanFeatureBounds (atomOwner ⟨3196,by decide⟩) (atomSpan ⟨3196,by decide⟩) (atomLeft ⟨3196,by decide⟩) (atomRight ⟨3196,by decide⟩) := by
  have hs : atomSpan ⟨3196,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3196,by decide⟩ = (⟨1050649589,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3196,by decide⟩ = (⟨141839635,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3196_0_0j0
  · exact n3196_0_0j1
  · exact n3196_0_0j2
  · exact n3196_0_0j3
  · exact n3196_0_0j4
  · exact n3196_0_0j5
  · exact n3196_0_0j6
  · exact n3196_0_0j7
  · exact n3196_0_0j8
  · exact n3196_0_0j9
  · exact n3196_0_0j10
private theorem n3197_0_0j0 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t0
private theorem n3197_0_0j1 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t1
private theorem n3197_0_0j2 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t2
private theorem n3197_0_0j3 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t3
private theorem n3197_0_0j5 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t5
private theorem n3197_0_0j6 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3197_0_0v (fun _ => activeSpan125) n3197_0_0t6
private theorem n3197_0_0j7 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t7
private theorem n3197_0_0j8 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t8
private theorem n3197_0_0j9 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3197_0_0v (by simp) n3197_0_0t9
private theorem n3197_0_0j4 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3197_valid endpointValue3198_valid endpointPass3197_4
private theorem n3197_0_0j10 : SpanFeatureComponent (atomOwner ⟨3197,by decide⟩) 125 (⟨141839635,226492416,by decide,by decide⟩ : ℚ) (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3197_valid endpointValue3198_valid endpointPass3197_10
theorem atomReplay3197 : Numerics.SpanFeatureBounds (atomOwner ⟨3197,by decide⟩) (atomSpan ⟨3197,by decide⟩) (atomLeft ⟨3197,by decide⟩) (atomRight ⟨3197,by decide⟩) := by
  have hs : atomSpan ⟨3197,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3197,by decide⟩ = (⟨141839635,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3197,by decide⟩ = (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3197_0_0j0
  · exact n3197_0_0j1
  · exact n3197_0_0j2
  · exact n3197_0_0j3
  · exact n3197_0_0j4
  · exact n3197_0_0j5
  · exact n3197_0_0j6
  · exact n3197_0_0j7
  · exact n3197_0_0j8
  · exact n3197_0_0j9
  · exact n3197_0_0j10
private theorem n3198_0_0j0 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t0
private theorem n3198_0_0j1 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t1
private theorem n3198_0_0j2 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t2
private theorem n3198_0_0j3 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t3
private theorem n3198_0_0j5 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t5
private theorem n3198_0_0j6 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3198_0_0v (fun _ => activeSpan125) n3198_0_0t6
private theorem n3198_0_0j7 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t7
private theorem n3198_0_0j8 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t8
private theorem n3198_0_0j9 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3198_0_0v (by simp) n3198_0_0t9
private theorem n3198_0_0j4 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3198_valid endpointValue3199_valid endpointPass3198_4
private theorem n3198_0_0j10 : SpanFeatureComponent (atomOwner ⟨3198,by decide⟩) 125 (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) (⟨656683,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3198_valid endpointValue3199_valid endpointPass3198_10
theorem atomReplay3198 : Numerics.SpanFeatureBounds (atomOwner ⟨3198,by decide⟩) (atomSpan ⟨3198,by decide⟩) (atomLeft ⟨3198,by decide⟩) (atomRight ⟨3198,by decide⟩) := by
  have hs : atomSpan ⟨3198,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3198,by decide⟩ = (⟨28368315901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3198,by decide⟩ = (⟨656683,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3198_0_0j0
  · exact n3198_0_0j1
  · exact n3198_0_0j2
  · exact n3198_0_0j3
  · exact n3198_0_0j4
  · exact n3198_0_0j5
  · exact n3198_0_0j6
  · exact n3198_0_0j7
  · exact n3198_0_0j8
  · exact n3198_0_0j9
  · exact n3198_0_0j10
private theorem n3199_0_0j0 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t0
private theorem n3199_0_0j1 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t1
private theorem n3199_0_0j2 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t2
private theorem n3199_0_0j3 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t3
private theorem n3199_0_0j5 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t5
private theorem n3199_0_0j6 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3199_0_0v (fun _ => activeSpan125) n3199_0_0t6
private theorem n3199_0_0j7 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t7
private theorem n3199_0_0j8 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t8
private theorem n3199_0_0j9 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3199_0_0v (by simp) n3199_0_0t9
private theorem n3199_0_0j4 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3199_valid endpointValue3200_valid endpointPass3199_4
private theorem n3199_0_0j10 : SpanFeatureComponent (atomOwner ⟨3199,by decide⟩) 125 (⟨656683,1048576,by decide,by decide⟩ : ℚ) (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3199_valid endpointValue3200_valid endpointPass3199_10
theorem atomReplay3199 : Numerics.SpanFeatureBounds (atomOwner ⟨3199,by decide⟩) (atomSpan ⟨3199,by decide⟩) (atomLeft ⟨3199,by decide⟩) (atomRight ⟨3199,by decide⟩) := by
  have hs : atomSpan ⟨3199,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3199,by decide⟩ = (⟨656683,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3199,by decide⟩ = (⟨28369096091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3199_0_0j0
  · exact n3199_0_0j1
  · exact n3199_0_0j2
  · exact n3199_0_0j3
  · exact n3199_0_0j4
  · exact n3199_0_0j5
  · exact n3199_0_0j6
  · exact n3199_0_0j7
  · exact n3199_0_0j8
  · exact n3199_0_0j9
  · exact n3199_0_0j10

theorem replayPart99 : CoversIndices AtomReplayed 3168 3200 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3168 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3168
  · intro h
    exact atomReplay3169
  · intro h
    exact atomReplay3170
  · intro h
    exact atomReplay3171
  · intro h
    exact atomReplay3172
  · intro h
    exact atomReplay3173
  · intro h
    exact atomReplay3174
  · intro h
    exact atomReplay3175
  · intro h
    exact atomReplay3176
  · intro h
    exact atomReplay3177
  · intro h
    exact atomReplay3178
  · intro h
    exact atomReplay3179
  · intro h
    exact atomReplay3180
  · intro h
    exact atomReplay3181
  · intro h
    exact atomReplay3182
  · intro h
    exact atomReplay3183
  · intro h
    exact atomReplay3184
  · intro h
    exact atomReplay3185
  · intro h
    exact atomReplay3186
  · intro h
    exact atomReplay3187
  · intro h
    exact atomReplay3188
  · intro h
    exact atomReplay3189
  · intro h
    exact atomReplay3190
  · intro h
    exact atomReplay3191
  · intro h
    exact atomReplay3192
  · intro h
    exact atomReplay3193
  · intro h
    exact atomReplay3194
  · intro h
    exact atomReplay3195
  · intro h
    exact atomReplay3196
  · intro h
    exact atomReplay3197
  · intro h
    exact atomReplay3198
  · intro h
    exact atomReplay3199
end Frankl.CertificateFeature
