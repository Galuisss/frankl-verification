import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part098
import Frankl.CertificateFeatureReplay.Part096
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3136_0_0j0 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t0
private theorem n3136_0_0j1 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t1
private theorem n3136_0_0j2 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t2
private theorem n3136_0_0j3 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t3
private theorem n3136_0_0j5 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t5
private theorem n3136_0_0j6 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3136_0_0v (fun _ => activeSpan125) n3136_0_0t6
private theorem n3136_0_0j7 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t7
private theorem n3136_0_0j8 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t8
private theorem n3136_0_0j9 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3136_0_0v (by simp) n3136_0_0t9
private theorem n3136_0_0j4 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3136_valid endpointValue3137_valid endpointPass3136_4
private theorem n3136_0_0j10 : SpanFeatureComponent (atomOwner ⟨3136,by decide⟩) 125 (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) (⟨141731401,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3136_valid endpointValue3137_valid endpointPass3136_10
theorem atomReplay3136 : Numerics.SpanFeatureBounds (atomOwner ⟨3136,by decide⟩) (atomSpan ⟨3136,by decide⟩) (atomLeft ⟨3136,by decide⟩) (atomRight ⟨3136,by decide⟩) := by
  have hs : atomSpan ⟨3136,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3136,by decide⟩ = (⟨1049850049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3136,by decide⟩ = (⟨141731401,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3136_0_0j0
  · exact n3136_0_0j1
  · exact n3136_0_0j2
  · exact n3136_0_0j3
  · exact n3136_0_0j4
  · exact n3136_0_0j5
  · exact n3136_0_0j6
  · exact n3136_0_0j7
  · exact n3136_0_0j8
  · exact n3136_0_0j9
  · exact n3136_0_0j10
private theorem n3137_0_0j0 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t0
private theorem n3137_0_0j1 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t1
private theorem n3137_0_0j2 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t2
private theorem n3137_0_0j3 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t3
private theorem n3137_0_0j5 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t5
private theorem n3137_0_0j6 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3137_0_0v (fun _ => activeSpan125) n3137_0_0t6
private theorem n3137_0_0j7 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t7
private theorem n3137_0_0j8 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t8
private theorem n3137_0_0j9 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3137_0_0v (by simp) n3137_0_0t9
private theorem n3137_0_0j4 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3137_valid endpointValue3138_valid endpointPass3137_4
private theorem n3137_0_0j10 : SpanFeatureComponent (atomOwner ⟨3137,by decide⟩) 125 (⟨141731401,226492416,by decide,by decide⟩ : ℚ) (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3137_valid endpointValue3138_valid endpointPass3137_10
theorem atomReplay3137 : Numerics.SpanFeatureBounds (atomOwner ⟨3137,by decide⟩) (atomSpan ⟨3137,by decide⟩) (atomLeft ⟨3137,by decide⟩) (atomRight ⟨3137,by decide⟩) := by
  have hs : atomSpan ⟨3137,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3137,by decide⟩ = (⟨141731401,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3137,by decide⟩ = (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3137_0_0j0
  · exact n3137_0_0j1
  · exact n3137_0_0j2
  · exact n3137_0_0j3
  · exact n3137_0_0j4
  · exact n3137_0_0j5
  · exact n3137_0_0j6
  · exact n3137_0_0j7
  · exact n3137_0_0j8
  · exact n3137_0_0j9
  · exact n3137_0_0j10
private theorem n3138_0_0j0 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t0
private theorem n3138_0_0j1 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t1
private theorem n3138_0_0j2 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t2
private theorem n3138_0_0j3 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t3
private theorem n3138_0_0j5 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t5
private theorem n3138_0_0j6 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3138_0_0v (fun _ => activeSpan125) n3138_0_0t6
private theorem n3138_0_0j7 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t7
private theorem n3138_0_0j8 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t8
private theorem n3138_0_0j9 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3138_0_0v (by simp) n3138_0_0t9
private theorem n3138_0_0j4 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3138_valid endpointValue3139_valid endpointPass3138_4
private theorem n3138_0_0j10 : SpanFeatureComponent (atomOwner ⟨3138,by decide⟩) 125 (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) (⟨801,1280,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3138_valid endpointValue3139_valid endpointPass3138_10
theorem atomReplay3138 : Numerics.SpanFeatureBounds (atomOwner ⟨3138,by decide⟩) (atomSpan ⟨3138,by decide⟩) (atomLeft ⟨3138,by decide⟩) (atomRight ⟨3138,by decide⟩) := by
  have hs : atomSpan ⟨3138,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3138,by decide⟩ = (⟨28346610241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3138,by decide⟩ = (⟨801,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3138_0_0j0
  · exact n3138_0_0j1
  · exact n3138_0_0j2
  · exact n3138_0_0j3
  · exact n3138_0_0j4
  · exact n3138_0_0j5
  · exact n3138_0_0j6
  · exact n3138_0_0j7
  · exact n3138_0_0j8
  · exact n3138_0_0j9
  · exact n3138_0_0j10
private theorem n3139_0_0j0 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t0
private theorem n3139_0_0j1 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t1
private theorem n3139_0_0j2 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t2
private theorem n3139_0_0j3 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t3
private theorem n3139_0_0j5 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t5
private theorem n3139_0_0j6 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3139_0_0v (fun _ => activeSpan125) n3139_0_0t6
private theorem n3139_0_0j7 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t7
private theorem n3139_0_0j8 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t8
private theorem n3139_0_0j9 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3139_0_0v (by simp) n3139_0_0t9
private theorem n3139_0_0j4 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3139_valid endpointValue3140_valid endpointPass3139_4
private theorem n3139_0_0j10 : SpanFeatureComponent (atomOwner ⟨3139,by decide⟩) 125 (⟨801,1280,by decide,by decide⟩ : ℚ) (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3139_valid endpointValue3140_valid endpointPass3139_10
theorem atomReplay3139 : Numerics.SpanFeatureBounds (atomOwner ⟨3139,by decide⟩) (atomSpan ⟨3139,by decide⟩) (atomLeft ⟨3139,by decide⟩) (atomRight ⟨3139,by decide⟩) := by
  have hs : atomSpan ⟨3139,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3139,by decide⟩ = (⟨801,1280,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3139,by decide⟩ = (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3139_0_0j0
  · exact n3139_0_0j1
  · exact n3139_0_0j2
  · exact n3139_0_0j3
  · exact n3139_0_0j4
  · exact n3139_0_0j5
  · exact n3139_0_0j6
  · exact n3139_0_0j7
  · exact n3139_0_0j8
  · exact n3139_0_0j9
  · exact n3139_0_0j10
private theorem n3140_0_0j0 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t0
private theorem n3140_0_0j1 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t1
private theorem n3140_0_0j2 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t2
private theorem n3140_0_0j3 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t3
private theorem n3140_0_0j5 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t5
private theorem n3140_0_0j6 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3140_0_0v (fun _ => activeSpan125) n3140_0_0t6
private theorem n3140_0_0j7 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t7
private theorem n3140_0_0j8 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t8
private theorem n3140_0_0j9 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3140_0_0v (by simp) n3140_0_0t9
private theorem n3140_0_0j4 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3140_valid endpointValue3141_valid endpointPass3140_4
private theorem n3140_0_0j10 : SpanFeatureComponent (atomOwner ⟨3140,by decide⟩) 125 (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3140_valid endpointValue3141_valid endpointPass3140_10
theorem atomReplay3140 : Numerics.SpanFeatureBounds (atomOwner ⟨3140,by decide⟩) (atomSpan ⟨3140,by decide⟩) (atomLeft ⟨3140,by decide⟩) (atomRight ⟨3140,by decide⟩) := by
  have hs : atomSpan ⟨3140,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3140,by decide⟩ = (⟨28347273791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3140,by decide⟩ = (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3140_0_0j0
  · exact n3140_0_0j1
  · exact n3140_0_0j2
  · exact n3140_0_0j3
  · exact n3140_0_0j4
  · exact n3140_0_0j5
  · exact n3140_0_0j6
  · exact n3140_0_0j7
  · exact n3140_0_0j8
  · exact n3140_0_0j9
  · exact n3140_0_0j10
private theorem n3141_0_0j0 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t0
private theorem n3141_0_0j1 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t1
private theorem n3141_0_0j2 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t2
private theorem n3141_0_0j3 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t3
private theorem n3141_0_0j5 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t5
private theorem n3141_0_0j6 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3141_0_0v (fun _ => activeSpan125) n3141_0_0t6
private theorem n3141_0_0j7 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t7
private theorem n3141_0_0j8 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t8
private theorem n3141_0_0j9 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3141_0_0v (by simp) n3141_0_0t9
private theorem n3141_0_0j4 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3141_valid endpointValue3142_valid endpointPass3141_4
private theorem n3141_0_0j10 : SpanFeatureComponent (atomOwner ⟨3141,by decide⟩) 125 (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) (⟨41996951,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3141_valid endpointValue3142_valid endpointPass3141_10
theorem atomReplay3141 : Numerics.SpanFeatureBounds (atomOwner ⟨3141,by decide⟩) (atomSpan ⟨3141,by decide⟩) (atomLeft ⟨3141,by decide⟩) (atomRight ⟨3141,by decide⟩) := by
  have hs : atomSpan ⟨3141,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3141,by decide⟩ = (⟨3543450911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3141,by decide⟩ = (⟨41996951,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3141_0_0j0
  · exact n3141_0_0j1
  · exact n3141_0_0j2
  · exact n3141_0_0j3
  · exact n3141_0_0j4
  · exact n3141_0_0j5
  · exact n3141_0_0j6
  · exact n3141_0_0j7
  · exact n3141_0_0j8
  · exact n3141_0_0j9
  · exact n3141_0_0j10
private theorem n3142_0_0j0 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t0
private theorem n3142_0_0j1 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t1
private theorem n3142_0_0j2 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t2
private theorem n3142_0_0j3 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t3
private theorem n3142_0_0j5 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t5
private theorem n3142_0_0j6 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3142_0_0v (fun _ => activeSpan125) n3142_0_0t6
private theorem n3142_0_0j7 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t7
private theorem n3142_0_0j8 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t8
private theorem n3142_0_0j9 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3142_0_0v (by simp) n3142_0_0t9
private theorem n3142_0_0j4 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3142_valid endpointValue3143_valid endpointPass3142_4
private theorem n3142_0_0j10 : SpanFeatureComponent (atomOwner ⟨3142,by decide⟩) 125 (⟨41996951,67108864,by decide,by decide⟩ : ℚ) (⟨442941839,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3142_valid endpointValue3143_valid endpointPass3142_10
theorem atomReplay3142 : Numerics.SpanFeatureBounds (atomOwner ⟨3142,by decide⟩) (atomSpan ⟨3142,by decide⟩) (atomLeft ⟨3142,by decide⟩) (atomRight ⟨3142,by decide⟩) := by
  have hs : atomSpan ⟨3142,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3142,by decide⟩ = (⟨41996951,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3142,by decide⟩ = (⟨442941839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3142_0_0j0
  · exact n3142_0_0j1
  · exact n3142_0_0j2
  · exact n3142_0_0j3
  · exact n3142_0_0j4
  · exact n3142_0_0j5
  · exact n3142_0_0j6
  · exact n3142_0_0j7
  · exact n3142_0_0j8
  · exact n3142_0_0j9
  · exact n3142_0_0j10
private theorem n3143_0_0j0 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t0
private theorem n3143_0_0j1 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t1
private theorem n3143_0_0j2 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t2
private theorem n3143_0_0j3 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t3
private theorem n3143_0_0j5 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t5
private theorem n3143_0_0j6 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3143_0_0v (fun _ => activeSpan125) n3143_0_0t6
private theorem n3143_0_0j7 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t7
private theorem n3143_0_0j8 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t8
private theorem n3143_0_0j9 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3143_0_0v (by simp) n3143_0_0t9
private theorem n3143_0_0j4 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3143_valid endpointValue3144_valid endpointPass3143_4
private theorem n3143_0_0j10 : SpanFeatureComponent (atomOwner ⟨3143,by decide⟩) 125 (⟨442941839,707788800,by decide,by decide⟩ : ℚ) (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3143_valid endpointValue3144_valid endpointPass3143_10
theorem atomReplay3143 : Numerics.SpanFeatureBounds (atomOwner ⟨3143,by decide⟩) (atomSpan ⟨3143,by decide⟩) (atomLeft ⟨3143,by decide⟩) (atomRight ⟨3143,by decide⟩) := by
  have hs : atomSpan ⟨3143,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3143,by decide⟩ = (⟨442941839,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3143,by decide⟩ = (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3143_0_0j0
  · exact n3143_0_0j1
  · exact n3143_0_0j2
  · exact n3143_0_0j3
  · exact n3143_0_0j4
  · exact n3143_0_0j5
  · exact n3143_0_0j6
  · exact n3143_0_0j7
  · exact n3143_0_0j8
  · exact n3143_0_0j9
  · exact n3143_0_0j10
private theorem n3144_0_0j0 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t0
private theorem n3144_0_0j1 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t1
private theorem n3144_0_0j2 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t2
private theorem n3144_0_0j3 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t3
private theorem n3144_0_0j5 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t5
private theorem n3144_0_0j6 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3144_0_0v (fun _ => activeSpan125) n3144_0_0t6
private theorem n3144_0_0j7 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t7
private theorem n3144_0_0j8 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t8
private theorem n3144_0_0j9 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3144_0_0v (by simp) n3144_0_0t9
private theorem n3144_0_0j4 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3144_valid endpointValue3145_valid endpointPass3144_4
private theorem n3144_0_0j10 : SpanFeatureComponent (atomOwner ⟨3144,by decide⟩) 125 (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) (⟨131245151,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3144_valid endpointValue3145_valid endpointPass3144_10
theorem atomReplay3144 : Numerics.SpanFeatureBounds (atomOwner ⟨3144,by decide⟩) (atomSpan ⟨3144,by decide⟩) (atomLeft ⟨3144,by decide⟩) (atomRight ⟨3144,by decide⟩) := by
  have hs : atomSpan ⟨3144,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3144,by decide⟩ = (⟨5669722919,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3144,by decide⟩ = (⟨131245151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3144_0_0j0
  · exact n3144_0_0j1
  · exact n3144_0_0j2
  · exact n3144_0_0j3
  · exact n3144_0_0j4
  · exact n3144_0_0j5
  · exact n3144_0_0j6
  · exact n3144_0_0j7
  · exact n3144_0_0j8
  · exact n3144_0_0j9
  · exact n3144_0_0j10
private theorem n3145_0_0j0 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t0
private theorem n3145_0_0j1 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t1
private theorem n3145_0_0j2 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t2
private theorem n3145_0_0j3 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t3
private theorem n3145_0_0j5 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t5
private theorem n3145_0_0j6 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3145_0_0v (fun _ => activeSpan125) n3145_0_0t6
private theorem n3145_0_0j7 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t7
private theorem n3145_0_0j8 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t8
private theorem n3145_0_0j9 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3145_0_0v (by simp) n3145_0_0t9
private theorem n3145_0_0j4 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3145_valid endpointValue3146_valid endpointPass3145_4
private theorem n3145_0_0j10 : SpanFeatureComponent (atomOwner ⟨3145,by decide⟩) 125 (⟨131245151,209715200,by decide,by decide⟩ : ℚ) (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3145_valid endpointValue3146_valid endpointPass3145_10
theorem atomReplay3145 : Numerics.SpanFeatureBounds (atomOwner ⟨3145,by decide⟩) (atomSpan ⟨3145,by decide⟩) (atomLeft ⟨3145,by decide⟩) (atomRight ⟨3145,by decide⟩) := by
  have hs : atomSpan ⟨3145,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3145,by decide⟩ = (⟨131245151,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3145,by decide⟩ = (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3145_0_0j0
  · exact n3145_0_0j1
  · exact n3145_0_0j2
  · exact n3145_0_0j3
  · exact n3145_0_0j4
  · exact n3145_0_0j5
  · exact n3145_0_0j6
  · exact n3145_0_0j7
  · exact n3145_0_0j8
  · exact n3145_0_0j9
  · exact n3145_0_0j10
private theorem n3146_0_0j0 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t0
private theorem n3146_0_0j1 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t1
private theorem n3146_0_0j2 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t2
private theorem n3146_0_0j3 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t3
private theorem n3146_0_0j5 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t5
private theorem n3146_0_0j6 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3146_0_0v (fun _ => activeSpan125) n3146_0_0t6
private theorem n3146_0_0j7 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t7
private theorem n3146_0_0j8 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t8
private theorem n3146_0_0j9 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3146_0_0v (by simp) n3146_0_0t9
private theorem n3146_0_0j4 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3146_valid endpointValue3147_valid endpointPass3146_4
private theorem n3146_0_0j10 : SpanFeatureComponent (atomOwner ⟨3146,by decide⟩) 125 (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) (⟨2214815,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3146_valid endpointValue3147_valid endpointPass3146_10
theorem atomReplay3146 : Numerics.SpanFeatureBounds (atomOwner ⟨3146,by decide⟩) (atomSpan ⟨3146,by decide⟩) (atomLeft ⟨3146,by decide⟩) (atomRight ⟨3146,by decide⟩) := by
  have hs : atomSpan ⟨3146,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3146,by decide⟩ = (⟨28349291753,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3146,by decide⟩ = (⟨2214815,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3146_0_0j0
  · exact n3146_0_0j1
  · exact n3146_0_0j2
  · exact n3146_0_0j3
  · exact n3146_0_0j4
  · exact n3146_0_0j5
  · exact n3146_0_0j6
  · exact n3146_0_0j7
  · exact n3146_0_0j8
  · exact n3146_0_0j9
  · exact n3146_0_0j10
private theorem n3147_0_0j0 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t0
private theorem n3147_0_0j1 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t1
private theorem n3147_0_0j2 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t2
private theorem n3147_0_0j3 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t3
private theorem n3147_0_0j5 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t5
private theorem n3147_0_0j6 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3147_0_0v (fun _ => activeSpan125) n3147_0_0t6
private theorem n3147_0_0j7 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t7
private theorem n3147_0_0j8 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t8
private theorem n3147_0_0j9 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3147_0_0v (by simp) n3147_0_0t9
private theorem n3147_0_0j4 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3147_valid endpointValue3148_valid endpointPass3147_4
private theorem n3147_0_0j10 : SpanFeatureComponent (atomOwner ⟨3147,by decide⟩) 125 (⟨2214815,3538944,by decide,by decide⟩ : ℚ) (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3147_valid endpointValue3148_valid endpointPass3147_10
theorem atomReplay3147 : Numerics.SpanFeatureBounds (atomOwner ⟨3147,by decide⟩) (atomSpan ⟨3147,by decide⟩) (atomLeft ⟨3147,by decide⟩) (atomRight ⟨3147,by decide⟩) := by
  have hs : atomSpan ⟨3147,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3147,by decide⟩ = (⟨2214815,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3147,by decide⟩ = (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3147_0_0j0
  · exact n3147_0_0j1
  · exact n3147_0_0j2
  · exact n3147_0_0j3
  · exact n3147_0_0j4
  · exact n3147_0_0j5
  · exact n3147_0_0j6
  · exact n3147_0_0j7
  · exact n3147_0_0j8
  · exact n3147_0_0j9
  · exact n3147_0_0j10
private theorem n3148_0_0j0 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t0
private theorem n3148_0_0j1 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t1
private theorem n3148_0_0j2 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t2
private theorem n3148_0_0j3 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t3
private theorem n3148_0_0j5 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t5
private theorem n3148_0_0j6 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3148_0_0v (fun _ => activeSpan125) n3148_0_0t6
private theorem n3148_0_0j7 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t7
private theorem n3148_0_0j8 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t8
private theorem n3148_0_0j9 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3148_0_0v (by simp) n3148_0_0t9
private theorem n3148_0_0j4 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3148_valid endpointValue3149_valid endpointPass3148_4
private theorem n3148_0_0j10 : SpanFeatureComponent (atomOwner ⟨3148,by decide⟩) 125 (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) (⟨141751579,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3148_valid endpointValue3149_valid endpointPass3148_10
theorem atomReplay3148 : Numerics.SpanFeatureBounds (atomOwner ⟨3148,by decide⟩) (atomSpan ⟨3148,by decide⟩) (atomLeft ⟨3148,by decide⟩) (atomRight ⟨3148,by decide⟩) := by
  have hs : atomSpan ⟨3148,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3148,by decide⟩ = (⟨1049999013,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3148,by decide⟩ = (⟨141751579,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3148_0_0j0
  · exact n3148_0_0j1
  · exact n3148_0_0j2
  · exact n3148_0_0j3
  · exact n3148_0_0j4
  · exact n3148_0_0j5
  · exact n3148_0_0j6
  · exact n3148_0_0j7
  · exact n3148_0_0j8
  · exact n3148_0_0j9
  · exact n3148_0_0j10
private theorem n3149_0_0j0 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t0
private theorem n3149_0_0j1 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t1
private theorem n3149_0_0j2 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t2
private theorem n3149_0_0j3 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t3
private theorem n3149_0_0j5 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t5
private theorem n3149_0_0j6 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3149_0_0v (fun _ => activeSpan125) n3149_0_0t6
private theorem n3149_0_0j7 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t7
private theorem n3149_0_0j8 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t8
private theorem n3149_0_0j9 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3149_0_0v (by simp) n3149_0_0t9
private theorem n3149_0_0j4 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3149_valid endpointValue3150_valid endpointPass3149_4
private theorem n3149_0_0j10 : SpanFeatureComponent (atomOwner ⟨3149,by decide⟩) 125 (⟨141751579,226492416,by decide,by decide⟩ : ℚ) (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3149_valid endpointValue3150_valid endpointPass3149_10
theorem atomReplay3149 : Numerics.SpanFeatureBounds (atomOwner ⟨3149,by decide⟩) (atomSpan ⟨3149,by decide⟩) (atomLeft ⟨3149,by decide⟩) (atomRight ⟨3149,by decide⟩) := by
  have hs : atomSpan ⟨3149,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3149,by decide⟩ = (⟨141751579,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3149,by decide⟩ = (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3149_0_0j0
  · exact n3149_0_0j1
  · exact n3149_0_0j2
  · exact n3149_0_0j3
  · exact n3149_0_0j4
  · exact n3149_0_0j5
  · exact n3149_0_0j6
  · exact n3149_0_0j7
  · exact n3149_0_0j8
  · exact n3149_0_0j9
  · exact n3149_0_0j10
private theorem n3150_0_0j0 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t0
private theorem n3150_0_0j1 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t1
private theorem n3150_0_0j2 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t2
private theorem n3150_0_0j3 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t3
private theorem n3150_0_0j5 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t5
private theorem n3150_0_0j6 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3150_0_0v (fun _ => activeSpan125) n3150_0_0t6
private theorem n3150_0_0j7 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t7
private theorem n3150_0_0j8 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t8
private theorem n3150_0_0j9 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3150_0_0v (by simp) n3150_0_0t9
private theorem n3150_0_0j4 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3150_valid endpointValue3151_valid endpointPass3150_4
private theorem n3150_0_0j10 : SpanFeatureComponent (atomOwner ⟨3150,by decide⟩) 125 (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) (⟨16406831,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3150_valid endpointValue3151_valid endpointPass3150_10
theorem atomReplay3150 : Numerics.SpanFeatureBounds (atomOwner ⟨3150,by decide⟩) (atomSpan ⟨3150,by decide⟩) (atomLeft ⟨3150,by decide⟩) (atomRight ⟨3150,by decide⟩) := by
  have hs : atomSpan ⟨3150,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3150,by decide⟩ = (⟨28350659341,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3150,by decide⟩ = (⟨16406831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3150_0_0j0
  · exact n3150_0_0j1
  · exact n3150_0_0j2
  · exact n3150_0_0j3
  · exact n3150_0_0j4
  · exact n3150_0_0j5
  · exact n3150_0_0j6
  · exact n3150_0_0j7
  · exact n3150_0_0j8
  · exact n3150_0_0j9
  · exact n3150_0_0j10
private theorem n3151_0_0j0 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t0
private theorem n3151_0_0j1 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t1
private theorem n3151_0_0j2 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t2
private theorem n3151_0_0j3 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t3
private theorem n3151_0_0j5 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t5
private theorem n3151_0_0j6 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3151_0_0v (fun _ => activeSpan125) n3151_0_0t6
private theorem n3151_0_0j7 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t7
private theorem n3151_0_0j8 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t8
private theorem n3151_0_0j9 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3151_0_0v (by simp) n3151_0_0t9
private theorem n3151_0_0j4 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3151_valid endpointValue3152_valid endpointPass3151_4
private theorem n3151_0_0j10 : SpanFeatureComponent (atomOwner ⟨3151,by decide⟩) 125 (⟨16406831,26214400,by decide,by decide⟩ : ℚ) (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3151_valid endpointValue3152_valid endpointPass3151_10
theorem atomReplay3151 : Numerics.SpanFeatureBounds (atomOwner ⟨3151,by decide⟩) (atomSpan ⟨3151,by decide⟩) (atomLeft ⟨3151,by decide⟩) (atomRight ⟨3151,by decide⟩) := by
  have hs : atomSpan ⟨3151,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3151,by decide⟩ = (⟨16406831,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3151,by decide⟩ = (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3151_0_0j0
  · exact n3151_0_0j1
  · exact n3151_0_0j2
  · exact n3151_0_0j3
  · exact n3151_0_0j4
  · exact n3151_0_0j5
  · exact n3151_0_0j6
  · exact n3151_0_0j7
  · exact n3151_0_0j8
  · exact n3151_0_0j9
  · exact n3151_0_0j10
private theorem n3152_0_0j0 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t0
private theorem n3152_0_0j1 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t1
private theorem n3152_0_0j2 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t2
private theorem n3152_0_0j3 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t3
private theorem n3152_0_0j5 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t5
private theorem n3152_0_0j6 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3152_0_0v (fun _ => activeSpan125) n3152_0_0t6
private theorem n3152_0_0j7 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t7
private theorem n3152_0_0j8 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t8
private theorem n3152_0_0j9 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3152_0_0v (by simp) n3152_0_0t9
private theorem n3152_0_0j4 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3152_valid endpointValue3153_valid endpointPass3152_4
private theorem n3152_0_0j10 : SpanFeatureComponent (atomOwner ⟨3152,by decide⟩) 125 (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3152_valid endpointValue3153_valid endpointPass3152_10
theorem atomReplay3152 : Numerics.SpanFeatureBounds (atomOwner ⟨3152,by decide⟩) (atomSpan ⟨3152,by decide⟩) (atomLeft ⟨3152,by decide⟩) (atomRight ⟨3152,by decide⟩) := by
  have hs : atomSpan ⟨3152,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3152,by decide⟩ = (⟨1134053987,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3152,by decide⟩ = (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3152_0_0j0
  · exact n3152_0_0j1
  · exact n3152_0_0j2
  · exact n3152_0_0j3
  · exact n3152_0_0j4
  · exact n3152_0_0j5
  · exact n3152_0_0j6
  · exact n3152_0_0j7
  · exact n3152_0_0j8
  · exact n3152_0_0j9
  · exact n3152_0_0j10
private theorem n3153_0_0j0 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t0
private theorem n3153_0_0j1 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t1
private theorem n3153_0_0j2 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t2
private theorem n3153_0_0j3 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t3
private theorem n3153_0_0j5 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t5
private theorem n3153_0_0j6 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3153_0_0v (fun _ => activeSpan125) n3153_0_0t6
private theorem n3153_0_0j7 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t7
private theorem n3153_0_0j8 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t8
private theorem n3153_0_0j9 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3153_0_0v (by simp) n3153_0_0t9
private theorem n3153_0_0j4 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3153_valid endpointValue3154_valid endpointPass3153_4
private theorem n3153_0_0j10 : SpanFeatureComponent (atomOwner ⟨3153,by decide⟩) 125 (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) (⟨210015143,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3153_valid endpointValue3154_valid endpointPass3153_10
theorem atomReplay3153 : Numerics.SpanFeatureBounds (atomOwner ⟨3153,by decide⟩) (atomSpan ⟨3153,by decide⟩) (atomLeft ⟨3153,by decide⟩) (atomRight ⟨3153,by decide⟩) := by
  have hs : atomSpan ⟨3153,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3153,by decide⟩ = (⟨3543962057,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3153,by decide⟩ = (⟨210015143,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3153_0_0j0
  · exact n3153_0_0j1
  · exact n3153_0_0j2
  · exact n3153_0_0j3
  · exact n3153_0_0j4
  · exact n3153_0_0j5
  · exact n3153_0_0j6
  · exact n3153_0_0j7
  · exact n3153_0_0j8
  · exact n3153_0_0j9
  · exact n3153_0_0j10
private theorem n3154_0_0j0 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t0
private theorem n3154_0_0j1 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t1
private theorem n3154_0_0j2 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t2
private theorem n3154_0_0j3 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t3
private theorem n3154_0_0j5 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t5
private theorem n3154_0_0j6 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3154_0_0v (fun _ => activeSpan125) n3154_0_0t6
private theorem n3154_0_0j7 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t7
private theorem n3154_0_0j8 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t8
private theorem n3154_0_0j9 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3154_0_0v (by simp) n3154_0_0t9
private theorem n3154_0_0j4 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3154_valid endpointValue3155_valid endpointPass3154_4
private theorem n3154_0_0j10 : SpanFeatureComponent (atomOwner ⟨3154,by decide⟩) 125 (⟨210015143,335544320,by decide,by decide⟩ : ℚ) (⟨6921971,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3154_valid endpointValue3155_valid endpointPass3154_10
theorem atomReplay3154 : Numerics.SpanFeatureBounds (atomOwner ⟨3154,by decide⟩) (atomSpan ⟨3154,by decide⟩) (atomLeft ⟨3154,by decide⟩) (atomRight ⟨3154,by decide⟩) := by
  have hs : atomSpan ⟨3154,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3154,by decide⟩ = (⟨210015143,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3154,by decide⟩ = (⟨6921971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3154_0_0j0
  · exact n3154_0_0j1
  · exact n3154_0_0j2
  · exact n3154_0_0j3
  · exact n3154_0_0j4
  · exact n3154_0_0j5
  · exact n3154_0_0j6
  · exact n3154_0_0j7
  · exact n3154_0_0j8
  · exact n3154_0_0j9
  · exact n3154_0_0j10
private theorem n3155_0_0j0 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t0
private theorem n3155_0_0j1 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t1
private theorem n3155_0_0j2 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t2
private theorem n3155_0_0j3 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t3
private theorem n3155_0_0j5 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t5
private theorem n3155_0_0j6 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3155_0_0v (fun _ => activeSpan125) n3155_0_0t6
private theorem n3155_0_0j7 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t7
private theorem n3155_0_0j8 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t8
private theorem n3155_0_0j9 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3155_0_0v (by simp) n3155_0_0t9
private theorem n3155_0_0j4 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3155_valid endpointValue3156_valid endpointPass3155_4
private theorem n3155_0_0j10 : SpanFeatureComponent (atomOwner ⟨3155,by decide⟩) 125 (⟨6921971,11059200,by decide,by decide⟩ : ℚ) (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3155_valid endpointValue3156_valid endpointPass3155_10
theorem atomReplay3155 : Numerics.SpanFeatureBounds (atomOwner ⟨3155,by decide⟩) (atomSpan ⟨3155,by decide⟩) (atomLeft ⟨3155,by decide⟩) (atomRight ⟨3155,by decide⟩) := by
  have hs : atomSpan ⟨3155,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3155,by decide⟩ = (⟨6921971,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3155,by decide⟩ = (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3155_0_0j0
  · exact n3155_0_0j1
  · exact n3155_0_0j2
  · exact n3155_0_0j3
  · exact n3155_0_0j4
  · exact n3155_0_0j5
  · exact n3155_0_0j6
  · exact n3155_0_0j7
  · exact n3155_0_0j8
  · exact n3155_0_0j9
  · exact n3155_0_0j10
private theorem n3156_0_0j0 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t0
private theorem n3156_0_0j1 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t1
private theorem n3156_0_0j2 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t2
private theorem n3156_0_0j3 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t3
private theorem n3156_0_0j5 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t5
private theorem n3156_0_0j6 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3156_0_0v (fun _ => activeSpan125) n3156_0_0t6
private theorem n3156_0_0j7 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t7
private theorem n3156_0_0j8 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t8
private theorem n3156_0_0j9 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3156_0_0v (by simp) n3156_0_0t9
private theorem n3156_0_0j4 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3156_valid endpointValue3157_valid endpointPass3156_4
private theorem n3156_0_0j10 : SpanFeatureComponent (atomOwner ⟨3156,by decide⟩) 125 (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) (⟨5250573,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3156_valid endpointValue3157_valid endpointPass3156_10
theorem atomReplay3156 : Numerics.SpanFeatureBounds (atomOwner ⟨3156,by decide⟩) (atomSpan ⟨3156,by decide⟩) (atomLeft ⟨3156,by decide⟩) (atomRight ⟨3156,by decide⟩) := by
  have hs : atomSpan ⟨3156,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3156,by decide⟩ = (⟨28352743183,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3156,by decide⟩ = (⟨5250573,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3156_0_0j0
  · exact n3156_0_0j1
  · exact n3156_0_0j2
  · exact n3156_0_0j3
  · exact n3156_0_0j4
  · exact n3156_0_0j5
  · exact n3156_0_0j6
  · exact n3156_0_0j7
  · exact n3156_0_0j8
  · exact n3156_0_0j9
  · exact n3156_0_0j10
private theorem n3157_0_0j0 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t0
private theorem n3157_0_0j1 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t1
private theorem n3157_0_0j2 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t2
private theorem n3157_0_0j3 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t3
private theorem n3157_0_0j5 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t5
private theorem n3157_0_0j6 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3157_0_0v (fun _ => activeSpan125) n3157_0_0t6
private theorem n3157_0_0j7 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t7
private theorem n3157_0_0j8 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t8
private theorem n3157_0_0j9 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3157_0_0v (by simp) n3157_0_0t9
private theorem n3157_0_0j4 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3157_valid endpointValue3158_valid endpointPass3157_4
private theorem n3157_0_0j10 : SpanFeatureComponent (atomOwner ⟨3157,by decide⟩) 125 (⟨5250573,8388608,by decide,by decide⟩ : ℚ) (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3157_valid endpointValue3158_valid endpointPass3157_10
theorem atomReplay3157 : Numerics.SpanFeatureBounds (atomOwner ⟨3157,by decide⟩) (atomSpan ⟨3157,by decide⟩) (atomLeft ⟨3157,by decide⟩) (atomRight ⟨3157,by decide⟩) := by
  have hs : atomSpan ⟨3157,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3157,by decide⟩ = (⟨5250573,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3157,by decide⟩ = (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3157_0_0j0
  · exact n3157_0_0j1
  · exact n3157_0_0j2
  · exact n3157_0_0j3
  · exact n3157_0_0j4
  · exact n3157_0_0j5
  · exact n3157_0_0j6
  · exact n3157_0_0j7
  · exact n3157_0_0j8
  · exact n3157_0_0j9
  · exact n3157_0_0j10
private theorem n3158_0_0j0 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t0
private theorem n3158_0_0j1 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t1
private theorem n3158_0_0j2 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t2
private theorem n3158_0_0j3 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t3
private theorem n3158_0_0j5 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t5
private theorem n3158_0_0j6 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3158_0_0v (fun _ => activeSpan125) n3158_0_0t6
private theorem n3158_0_0j7 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t7
private theorem n3158_0_0j8 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t8
private theorem n3158_0_0j9 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3158_0_0v (by simp) n3158_0_0t9
private theorem n3158_0_0j4 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3158_valid endpointValue3159_valid endpointPass3158_4
private theorem n3158_0_0j10 : SpanFeatureComponent (atomOwner ⟨3158,by decide⟩) 125 (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) (⟨88605623,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3158_valid endpointValue3159_valid endpointPass3158_10
theorem atomReplay3158 : Numerics.SpanFeatureBounds (atomOwner ⟨3158,by decide⟩) (atomSpan ⟨3158,by decide⟩) (atomLeft ⟨3158,by decide⟩) (atomRight ⟨3158,by decide⟩) := by
  have hs : atomSpan ⟨3158,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3158,by decide⟩ = (⟨28353446261,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3158,by decide⟩ = (⟨88605623,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3158_0_0j0
  · exact n3158_0_0j1
  · exact n3158_0_0j2
  · exact n3158_0_0j3
  · exact n3158_0_0j4
  · exact n3158_0_0j5
  · exact n3158_0_0j6
  · exact n3158_0_0j7
  · exact n3158_0_0j8
  · exact n3158_0_0j9
  · exact n3158_0_0j10
private theorem n3159_0_0j0 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t0
private theorem n3159_0_0j1 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t1
private theorem n3159_0_0j2 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t2
private theorem n3159_0_0j3 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t3
private theorem n3159_0_0j5 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t5
private theorem n3159_0_0j6 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3159_0_0v (fun _ => activeSpan125) n3159_0_0t6
private theorem n3159_0_0j7 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t7
private theorem n3159_0_0j8 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t8
private theorem n3159_0_0j9 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3159_0_0v (by simp) n3159_0_0t9
private theorem n3159_0_0j4 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3159_valid endpointValue3160_valid endpointPass3159_4
private theorem n3159_0_0j10 : SpanFeatureComponent (atomOwner ⟨3159,by decide⟩) 125 (⟨88605623,141557760,by decide,by decide⟩ : ℚ) (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3159_valid endpointValue3160_valid endpointPass3159_10
theorem atomReplay3159 : Numerics.SpanFeatureBounds (atomOwner ⟨3159,by decide⟩) (atomSpan ⟨3159,by decide⟩) (atomLeft ⟨3159,by decide⟩) (atomRight ⟨3159,by decide⟩) := by
  have hs : atomSpan ⟨3159,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3159,by decide⟩ = (⟨88605623,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3159,by decide⟩ = (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3159_0_0j0
  · exact n3159_0_0j1
  · exact n3159_0_0j2
  · exact n3159_0_0j3
  · exact n3159_0_0j4
  · exact n3159_0_0j5
  · exact n3159_0_0j6
  · exact n3159_0_0j7
  · exact n3159_0_0j8
  · exact n3159_0_0j9
  · exact n3159_0_0j10
private theorem n3160_0_0j0 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t0
private theorem n3160_0_0j1 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t1
private theorem n3160_0_0j2 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t2
private theorem n3160_0_0j3 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t3
private theorem n3160_0_0j5 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t5
private theorem n3160_0_0j6 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3160_0_0v (fun _ => activeSpan125) n3160_0_0t6
private theorem n3160_0_0j7 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t7
private theorem n3160_0_0j8 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t8
private theorem n3160_0_0j9 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3160_0_0v (by simp) n3160_0_0t9
private theorem n3160_0_0j4 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3160_valid endpointValue3161_valid endpointPass3160_4
private theorem n3160_0_0j10 : SpanFeatureComponent (atomOwner ⟨3160,by decide⟩) 125 (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3160_valid endpointValue3161_valid endpointPass3160_10
theorem atomReplay3160 : Numerics.SpanFeatureBounds (atomOwner ⟨3160,by decide⟩) (atomSpan ⟨3160,by decide⟩) (atomLeft ⟨3160,by decide⟩) (atomRight ⟨3160,by decide⟩) := by
  have hs : atomSpan ⟨3160,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3160,by decide⟩ = (⟨1050153833,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3160,by decide⟩ = (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3160_0_0j0
  · exact n3160_0_0j1
  · exact n3160_0_0j2
  · exact n3160_0_0j3
  · exact n3160_0_0j4
  · exact n3160_0_0j5
  · exact n3160_0_0j6
  · exact n3160_0_0j7
  · exact n3160_0_0j8
  · exact n3160_0_0j9
  · exact n3160_0_0j10
private theorem n3161_0_0j0 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t0
private theorem n3161_0_0j1 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t1
private theorem n3161_0_0j2 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t2
private theorem n3161_0_0j3 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t3
private theorem n3161_0_0j5 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t5
private theorem n3161_0_0j6 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3161_0_0v (fun _ => activeSpan125) n3161_0_0t6
private theorem n3161_0_0j7 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t7
private theorem n3161_0_0j8 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t8
private theorem n3161_0_0j9 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3161_0_0v (by simp) n3161_0_0t9
private theorem n3161_0_0j4 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3161_valid endpointValue3162_valid endpointPass3161_4
private theorem n3161_0_0j10 : SpanFeatureComponent (atomOwner ⟨3161,by decide⟩) 125 (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3161_valid endpointValue3162_valid endpointPass3161_10
theorem atomReplay3161 : Numerics.SpanFeatureBounds (atomOwner ⟨3161,by decide⟩) (atomSpan ⟨3161,by decide⟩) (atomLeft ⟨3161,by decide⟩) (atomRight ⟨3161,by decide⟩) := by
  have hs : atomSpan ⟨3161,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3161,by decide⟩ = (⟨3544313581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3161,by decide⟩ = (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3161_0_0j0
  · exact n3161_0_0j1
  · exact n3161_0_0j2
  · exact n3161_0_0j3
  · exact n3161_0_0j4
  · exact n3161_0_0j5
  · exact n3161_0_0j6
  · exact n3161_0_0j7
  · exact n3161_0_0j8
  · exact n3161_0_0j9
  · exact n3161_0_0j10
private theorem n3162_0_0j0 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t0
private theorem n3162_0_0j1 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t1
private theorem n3162_0_0j2 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t2
private theorem n3162_0_0j3 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t3
private theorem n3162_0_0j5 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t5
private theorem n3162_0_0j6 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3162_0_0v (fun _ => activeSpan125) n3162_0_0t6
private theorem n3162_0_0j7 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t7
private theorem n3162_0_0j8 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t8
private theorem n3162_0_0j9 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3162_0_0v (by simp) n3162_0_0t9
private theorem n3162_0_0j4 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3162_valid endpointValue3163_valid endpointPass3162_4
private theorem n3162_0_0j10 : SpanFeatureComponent (atomOwner ⟨3162,by decide⟩) 125 (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) (⟨2051159,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3162_valid endpointValue3163_valid endpointPass3162_10
theorem atomReplay3162 : Numerics.SpanFeatureBounds (atomOwner ⟨3162,by decide⟩) (atomSpan ⟨3162,by decide⟩) (atomLeft ⟨3162,by decide⟩) (atomRight ⟨3162,by decide⟩) := by
  have hs : atomSpan ⟨3162,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3162,by decide⟩ = (⟨1134194593,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3162,by decide⟩ = (⟨2051159,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3162_0_0j0
  · exact n3162_0_0j1
  · exact n3162_0_0j2
  · exact n3162_0_0j3
  · exact n3162_0_0j4
  · exact n3162_0_0j5
  · exact n3162_0_0j6
  · exact n3162_0_0j7
  · exact n3162_0_0j8
  · exact n3162_0_0j9
  · exact n3162_0_0j10
private theorem n3163_0_0j0 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t0
private theorem n3163_0_0j1 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t1
private theorem n3163_0_0j2 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t2
private theorem n3163_0_0j3 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t3
private theorem n3163_0_0j5 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t5
private theorem n3163_0_0j6 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3163_0_0v (fun _ => activeSpan125) n3163_0_0t6
private theorem n3163_0_0j7 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t7
private theorem n3163_0_0j8 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t8
private theorem n3163_0_0j9 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3163_0_0v (by simp) n3163_0_0t9
private theorem n3163_0_0j4 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3163_valid endpointValue3164_valid endpointPass3163_4
private theorem n3163_0_0j10 : SpanFeatureComponent (atomOwner ⟨3163,by decide⟩) 125 (⟨2051159,3276800,by decide,by decide⟩ : ℚ) (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3163_valid endpointValue3164_valid endpointPass3163_10
theorem atomReplay3163 : Numerics.SpanFeatureBounds (atomOwner ⟨3163,by decide⟩) (atomSpan ⟨3163,by decide⟩) (atomLeft ⟨3163,by decide⟩) (atomRight ⟨3163,by decide⟩) := by
  have hs : atomSpan ⟨3163,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3163,by decide⟩ = (⟨2051159,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3163,by decide⟩ = (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3163_0_0j0
  · exact n3163_0_0j1
  · exact n3163_0_0j2
  · exact n3163_0_0j3
  · exact n3163_0_0j4
  · exact n3163_0_0j5
  · exact n3163_0_0j6
  · exact n3163_0_0j7
  · exact n3163_0_0j8
  · exact n3163_0_0j9
  · exact n3163_0_0j10
private theorem n3164_0_0j0 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t0
private theorem n3164_0_0j1 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t1
private theorem n3164_0_0j2 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t2
private theorem n3164_0_0j3 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t3
private theorem n3164_0_0j5 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t5
private theorem n3164_0_0j6 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3164_0_0v (fun _ => activeSpan125) n3164_0_0t6
private theorem n3164_0_0j7 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t7
private theorem n3164_0_0j8 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t8
private theorem n3164_0_0j9 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3164_0_0v (by simp) n3164_0_0t9
private theorem n3164_0_0j4 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3164_valid endpointValue3165_valid endpointPass3164_4
private theorem n3164_0_0j10 : SpanFeatureComponent (atomOwner ⟨3164,by decide⟩) 125 (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3164_valid endpointValue3165_valid endpointPass3164_10
theorem atomReplay3164 : Numerics.SpanFeatureBounds (atomOwner ⟨3164,by decide⟩) (atomSpan ⟨3164,by decide⟩) (atomLeft ⟨3164,by decide⟩) (atomRight ⟨3164,by decide⟩) := by
  have hs : atomSpan ⟨3164,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3164,by decide⟩ = (⟨5671116043,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3164,by decide⟩ = (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3164_0_0j0
  · exact n3164_0_0j1
  · exact n3164_0_0j2
  · exact n3164_0_0j3
  · exact n3164_0_0j4
  · exact n3164_0_0j5
  · exact n3164_0_0j6
  · exact n3164_0_0j7
  · exact n3164_0_0j8
  · exact n3164_0_0j9
  · exact n3164_0_0j10
private theorem n3165_0_0j0 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t0
private theorem n3165_0_0j1 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t1
private theorem n3165_0_0j2 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t2
private theorem n3165_0_0j3 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t3
private theorem n3165_0_0j5 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t5
private theorem n3165_0_0j6 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3165_0_0v (fun _ => activeSpan125) n3165_0_0t6
private theorem n3165_0_0j7 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t7
private theorem n3165_0_0j8 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t8
private theorem n3165_0_0j9 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3165_0_0v (by simp) n3165_0_0t9
private theorem n3165_0_0j4 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3165_valid endpointValue3166_valid endpointPass3165_4
private theorem n3165_0_0j10 : SpanFeatureComponent (atomOwner ⟨3165,by decide⟩) 125 (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3165_valid endpointValue3166_valid endpointPass3165_10
theorem atomReplay3165 : Numerics.SpanFeatureBounds (atomOwner ⟨3165,by decide⟩) (atomSpan ⟨3165,by decide⟩) (atomLeft ⟨3165,by decide⟩) (atomRight ⟨3165,by decide⟩) := by
  have hs : atomSpan ⟨3165,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3165,by decide⟩ = (⟨3544492427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3165,by decide⟩ = (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3165_0_0j0
  · exact n3165_0_0j1
  · exact n3165_0_0j2
  · exact n3165_0_0j3
  · exact n3165_0_0j4
  · exact n3165_0_0j5
  · exact n3165_0_0j6
  · exact n3165_0_0j7
  · exact n3165_0_0j8
  · exact n3165_0_0j9
  · exact n3165_0_0j10
private theorem n3166_0_0j0 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t0
private theorem n3166_0_0j1 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t1
private theorem n3166_0_0j2 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t2
private theorem n3166_0_0j3 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t3
private theorem n3166_0_0j5 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t5
private theorem n3166_0_0j6 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3166_0_0v (fun _ => activeSpan125) n3166_0_0t6
private theorem n3166_0_0j7 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t7
private theorem n3166_0_0j8 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t8
private theorem n3166_0_0j9 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3166_0_0v (by simp) n3166_0_0t9
private theorem n3166_0_0j4 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3166_valid endpointValue3167_valid endpointPass3166_4
private theorem n3166_0_0j10 : SpanFeatureComponent (atomOwner ⟨3166,by decide⟩) 125 (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) (⟨17722913,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3166_valid endpointValue3167_valid endpointPass3166_10
theorem atomReplay3166 : Numerics.SpanFeatureBounds (atomOwner ⟨3166,by decide⟩) (atomSpan ⟨3166,by decide⟩) (atomLeft ⟨3166,by decide⟩) (atomRight ⟨3166,by decide⟩) := by
  have hs : atomSpan ⟨3166,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3166,by decide⟩ = (⟨1050233319,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3166,by decide⟩ = (⟨17722913,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3166_0_0j0
  · exact n3166_0_0j1
  · exact n3166_0_0j2
  · exact n3166_0_0j3
  · exact n3166_0_0j4
  · exact n3166_0_0j5
  · exact n3166_0_0j6
  · exact n3166_0_0j7
  · exact n3166_0_0j8
  · exact n3166_0_0j9
  · exact n3166_0_0j10
private theorem n3167_0_0j0 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t0
private theorem n3167_0_0j1 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t1
private theorem n3167_0_0j2 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t2
private theorem n3167_0_0j3 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t3
private theorem n3167_0_0j5 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t5
private theorem n3167_0_0j6 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3167_0_0v (fun _ => activeSpan125) n3167_0_0t6
private theorem n3167_0_0j7 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t7
private theorem n3167_0_0j8 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t8
private theorem n3167_0_0j9 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3167_0_0v (by simp) n3167_0_0t9
private theorem n3167_0_0j4 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3167_valid endpointValue3168_valid endpointPass3167_4
private theorem n3167_0_0j10 : SpanFeatureComponent (atomOwner ⟨3167,by decide⟩) 125 (⟨17722913,28311552,by decide,by decide⟩ : ℚ) (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3167_valid endpointValue3168_valid endpointPass3167_10
theorem atomReplay3167 : Numerics.SpanFeatureBounds (atomOwner ⟨3167,by decide⟩) (atomSpan ⟨3167,by decide⟩) (atomLeft ⟨3167,by decide⟩) (atomRight ⟨3167,by decide⟩) := by
  have hs : atomSpan ⟨3167,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3167,by decide⟩ = (⟨17722913,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3167,by decide⟩ = (⟨28357022971,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3167_0_0j0
  · exact n3167_0_0j1
  · exact n3167_0_0j2
  · exact n3167_0_0j3
  · exact n3167_0_0j4
  · exact n3167_0_0j5
  · exact n3167_0_0j6
  · exact n3167_0_0j7
  · exact n3167_0_0j8
  · exact n3167_0_0j9
  · exact n3167_0_0j10

theorem replayPart98 : CoversIndices AtomReplayed 3136 3168 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3136 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3136
  · intro h
    exact atomReplay3137
  · intro h
    exact atomReplay3138
  · intro h
    exact atomReplay3139
  · intro h
    exact atomReplay3140
  · intro h
    exact atomReplay3141
  · intro h
    exact atomReplay3142
  · intro h
    exact atomReplay3143
  · intro h
    exact atomReplay3144
  · intro h
    exact atomReplay3145
  · intro h
    exact atomReplay3146
  · intro h
    exact atomReplay3147
  · intro h
    exact atomReplay3148
  · intro h
    exact atomReplay3149
  · intro h
    exact atomReplay3150
  · intro h
    exact atomReplay3151
  · intro h
    exact atomReplay3152
  · intro h
    exact atomReplay3153
  · intro h
    exact atomReplay3154
  · intro h
    exact atomReplay3155
  · intro h
    exact atomReplay3156
  · intro h
    exact atomReplay3157
  · intro h
    exact atomReplay3158
  · intro h
    exact atomReplay3159
  · intro h
    exact atomReplay3160
  · intro h
    exact atomReplay3161
  · intro h
    exact atomReplay3162
  · intro h
    exact atomReplay3163
  · intro h
    exact atomReplay3164
  · intro h
    exact atomReplay3165
  · intro h
    exact atomReplay3166
  · intro h
    exact atomReplay3167
end Frankl.CertificateFeature
