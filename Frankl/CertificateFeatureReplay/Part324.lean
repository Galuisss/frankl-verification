import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part324
import Frankl.CertificateFeatureReplay.Part322
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10368_0_0j0 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t0
private theorem n10368_0_0j1 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t1
private theorem n10368_0_0j2 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t2
private theorem n10368_0_0j3 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t3
private theorem n10368_0_0j5 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t5
private theorem n10368_0_0j6 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10368_0_0v (fun _ => activeSpan137) n10368_0_0t6
private theorem n10368_0_0j7 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t7
private theorem n10368_0_0j8 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t8
private theorem n10368_0_0j9 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10368_0_0v (by simp) n10368_0_0t9
private theorem n10368_0_0j4 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10368_valid endpointValue10369_valid endpointPass10368_4
private theorem n10368_0_0j10 : SpanFeatureComponent (atomOwner ⟨10368,by decide⟩) 137 (⟨17963911,26214400,by decide,by decide⟩ : ℚ) (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10368_valid endpointValue10369_valid endpointPass10368_10
theorem atomReplay10368 : Numerics.SpanFeatureBounds (atomOwner ⟨10368,by decide⟩) (atomSpan ⟨10368,by decide⟩) (atomLeft ⟨10368,by decide⟩) (atomRight ⟨10368,by decide⟩) := by
  have hs : atomSpan ⟨10368,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10368,by decide⟩ = (⟨17963911,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10368,by decide⟩ = (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10368_0_0j0
  · exact n10368_0_0j1
  · exact n10368_0_0j2
  · exact n10368_0_0j3
  · exact n10368_0_0j4
  · exact n10368_0_0j5
  · exact n10368_0_0j6
  · exact n10368_0_0j7
  · exact n10368_0_0j8
  · exact n10368_0_0j9
  · exact n10368_0_0j10
private theorem n10369_0_0j0 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t0
private theorem n10369_0_0j1 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t1
private theorem n10369_0_0j2 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t2
private theorem n10369_0_0j3 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t3
private theorem n10369_0_0j5 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t5
private theorem n10369_0_0j6 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10369_0_0v (fun _ => activeSpan137) n10369_0_0t6
private theorem n10369_0_0j7 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t7
private theorem n10369_0_0j8 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t8
private theorem n10369_0_0j9 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10369_0_0v (by simp) n10369_0_0t9
private theorem n10369_0_0j4 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10369_valid endpointValue10370_valid endpointPass10369_4
private theorem n10369_0_0j10 : SpanFeatureComponent (atomOwner ⟨10369,by decide⟩) 137 (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10369_valid endpointValue10370_valid endpointPass10369_10
theorem atomReplay10369 : Numerics.SpanFeatureBounds (atomOwner ⟨10369,by decide⟩) (atomSpan ⟨10369,by decide⟩) (atomLeft ⟨10369,by decide⟩) (atomRight ⟨10369,by decide⟩) := by
  have hs : atomSpan ⟨10369,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10369,by decide⟩ = (⟨1241674115,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10369,by decide⟩ = (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10369_0_0j0
  · exact n10369_0_0j1
  · exact n10369_0_0j2
  · exact n10369_0_0j3
  · exact n10369_0_0j4
  · exact n10369_0_0j5
  · exact n10369_0_0j6
  · exact n10369_0_0j7
  · exact n10369_0_0j8
  · exact n10369_0_0j9
  · exact n10369_0_0j10
private theorem n10370_0_0j0 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t0
private theorem n10370_0_0j1 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t1
private theorem n10370_0_0j2 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t2
private theorem n10370_0_0j3 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t3
private theorem n10370_0_0j5 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t5
private theorem n10370_0_0j6 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10370_0_0v (fun _ => activeSpan137) n10370_0_0t6
private theorem n10370_0_0j7 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t7
private theorem n10370_0_0j8 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t8
private theorem n10370_0_0j9 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10370_0_0v (by simp) n10370_0_0t9
private theorem n10370_0_0j4 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10370_valid endpointValue10371_valid endpointPass10370_4
private theorem n10370_0_0j10 : SpanFeatureComponent (atomOwner ⟨10370,by decide⟩) 137 (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10370_valid endpointValue10371_valid endpointPass10370_10
theorem atomReplay10370 : Numerics.SpanFeatureBounds (atomOwner ⟨10370,by decide⟩) (atomSpan ⟨10370,by decide⟩) (atomLeft ⟨10370,by decide⟩) (atomRight ⟨10370,by decide⟩) := by
  have hs : atomSpan ⟨10370,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10370,by decide⟩ = (⟨3880258649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10370,by decide⟩ = (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10370_0_0j0
  · exact n10370_0_0j1
  · exact n10370_0_0j2
  · exact n10370_0_0j3
  · exact n10370_0_0j4
  · exact n10370_0_0j5
  · exact n10370_0_0j6
  · exact n10370_0_0j7
  · exact n10370_0_0j8
  · exact n10370_0_0j9
  · exact n10370_0_0j10
private theorem n10371_0_0j0 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t0
private theorem n10371_0_0j1 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t1
private theorem n10371_0_0j2 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t2
private theorem n10371_0_0j3 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t3
private theorem n10371_0_0j5 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t5
private theorem n10371_0_0j6 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10371_0_0v (fun _ => activeSpan137) n10371_0_0t6
private theorem n10371_0_0j7 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t7
private theorem n10371_0_0j8 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t8
private theorem n10371_0_0j9 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10371_0_0v (by simp) n10371_0_0t9
private theorem n10371_0_0j4 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10371_valid endpointValue10372_valid endpointPass10371_4
private theorem n10371_0_0j10 : SpanFeatureComponent (atomOwner ⟨10371,by decide⟩) 137 (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) (⟨7578737,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10371_valid endpointValue10372_valid endpointPass10371_10
theorem atomReplay10371 : Numerics.SpanFeatureBounds (atomOwner ⟨10371,by decide⟩) (atomSpan ⟨10371,by decide⟩) (atomLeft ⟨10371,by decide⟩) (atomRight ⟨10371,by decide⟩) := by
  have hs : atomSpan ⟨10371,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10371,by decide⟩ = (⟨1149714339,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10371,by decide⟩ = (⟨7578737,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10371_0_0j0
  · exact n10371_0_0j1
  · exact n10371_0_0j2
  · exact n10371_0_0j3
  · exact n10371_0_0j4
  · exact n10371_0_0j5
  · exact n10371_0_0j6
  · exact n10371_0_0j7
  · exact n10371_0_0j8
  · exact n10371_0_0j9
  · exact n10371_0_0j10
private theorem n10372_0_0j0 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t0
private theorem n10372_0_0j1 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t1
private theorem n10372_0_0j2 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t2
private theorem n10372_0_0j3 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t3
private theorem n10372_0_0j5 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t5
private theorem n10372_0_0j6 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10372_0_0v (fun _ => activeSpan137) n10372_0_0t6
private theorem n10372_0_0j7 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t7
private theorem n10372_0_0j8 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t8
private theorem n10372_0_0j9 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10372_0_0v (by simp) n10372_0_0t9
private theorem n10372_0_0j4 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10372_valid endpointValue10373_valid endpointPass10372_4
private theorem n10372_0_0j10 : SpanFeatureComponent (atomOwner ⟨10372,by decide⟩) 137 (⟨7578737,11059200,by decide,by decide⟩ : ℚ) (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10372_valid endpointValue10373_valid endpointPass10372_10
theorem atomReplay10372 : Numerics.SpanFeatureBounds (atomOwner ⟨10372,by decide⟩) (atomSpan ⟨10372,by decide⟩) (atomLeft ⟨10372,by decide⟩) (atomRight ⟨10372,by decide⟩) := by
  have hs : atomSpan ⟨10372,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10372,by decide⟩ = (⟨7578737,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10372,by decide⟩ = (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10372_0_0j0
  · exact n10372_0_0j1
  · exact n10372_0_0j2
  · exact n10372_0_0j3
  · exact n10372_0_0j4
  · exact n10372_0_0j5
  · exact n10372_0_0j6
  · exact n10372_0_0j7
  · exact n10372_0_0j8
  · exact n10372_0_0j9
  · exact n10372_0_0j10
private theorem n10373_0_0j0 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t0
private theorem n10373_0_0j1 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t1
private theorem n10373_0_0j2 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t2
private theorem n10373_0_0j3 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t3
private theorem n10373_0_0j5 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t5
private theorem n10373_0_0j6 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10373_0_0v (fun _ => activeSpan137) n10373_0_0t6
private theorem n10373_0_0j7 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t7
private theorem n10373_0_0j8 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t8
private theorem n10373_0_0j9 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10373_0_0v (by simp) n10373_0_0t9
private theorem n10373_0_0j4 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10373_valid endpointValue10374_valid endpointPass10373_4
private theorem n10373_0_0j10 : SpanFeatureComponent (atomOwner ⟨10373,by decide⟩) 137 (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) (⟨28743473,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10373_valid endpointValue10374_valid endpointPass10373_10
theorem atomReplay10373 : Numerics.SpanFeatureBounds (atomOwner ⟨10373,by decide⟩) (atomSpan ⟨10373,by decide⟩) (atomLeft ⟨10373,by decide⟩) (atomRight ⟨10373,by decide⟩) := by
  have hs : atomSpan ⟨10373,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10373,by decide⟩ = (⟨31042727983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10373,by decide⟩ = (⟨28743473,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10373_0_0j0
  · exact n10373_0_0j1
  · exact n10373_0_0j2
  · exact n10373_0_0j3
  · exact n10373_0_0j4
  · exact n10373_0_0j5
  · exact n10373_0_0j6
  · exact n10373_0_0j7
  · exact n10373_0_0j8
  · exact n10373_0_0j9
  · exact n10373_0_0j10
private theorem n10374_0_0j0 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t0
private theorem n10374_0_0j1 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t1
private theorem n10374_0_0j2 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t2
private theorem n10374_0_0j3 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t3
private theorem n10374_0_0j5 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t5
private theorem n10374_0_0j6 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10374_0_0v (fun _ => activeSpan137) n10374_0_0t6
private theorem n10374_0_0j7 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t7
private theorem n10374_0_0j8 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t8
private theorem n10374_0_0j9 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10374_0_0v (by simp) n10374_0_0t9
private theorem n10374_0_0j4 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10374_valid endpointValue10375_valid endpointPass10374_4
private theorem n10374_0_0j10 : SpanFeatureComponent (atomOwner ⟨10374,by decide⟩) 137 (⟨28743473,41943040,by decide,by decide⟩ : ℚ) (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10374_valid endpointValue10375_valid endpointPass10374_10
theorem atomReplay10374 : Numerics.SpanFeatureBounds (atomOwner ⟨10374,by decide⟩) (atomSpan ⟨10374,by decide⟩) (atomLeft ⟨10374,by decide⟩) (atomRight ⟨10374,by decide⟩) := by
  have hs : atomSpan ⟨10374,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10374,by decide⟩ = (⟨28743473,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10374,by decide⟩ = (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10374_0_0j0
  · exact n10374_0_0j1
  · exact n10374_0_0j2
  · exact n10374_0_0j3
  · exact n10374_0_0j4
  · exact n10374_0_0j5
  · exact n10374_0_0j6
  · exact n10374_0_0j7
  · exact n10374_0_0j8
  · exact n10374_0_0j9
  · exact n10374_0_0j10
private theorem n10375_0_0j0 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t0
private theorem n10375_0_0j1 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t1
private theorem n10375_0_0j2 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t2
private theorem n10375_0_0j3 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t3
private theorem n10375_0_0j5 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t5
private theorem n10375_0_0j6 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10375_0_0v (fun _ => activeSpan137) n10375_0_0t6
private theorem n10375_0_0j7 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t7
private theorem n10375_0_0j8 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t8
private theorem n10375_0_0j9 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10375_0_0v (by simp) n10375_0_0t9
private theorem n10375_0_0j4 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10375_valid endpointValue10376_valid endpointPass10375_4
private theorem n10375_0_0j10 : SpanFeatureComponent (atomOwner ⟨10375,by decide⟩) 137 (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) (⟨485053147,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10375_valid endpointValue10376_valid endpointPass10375_10
theorem atomReplay10375 : Numerics.SpanFeatureBounds (atomOwner ⟨10375,by decide⟩) (atomSpan ⟨10375,by decide⟩) (atomLeft ⟨10375,by decide⟩) (atomRight ⟨10375,by decide⟩) := by
  have hs : atomSpan ⟨10375,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10375,by decide⟩ = (⟨31043175317,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10375,by decide⟩ = (⟨485053147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10375_0_0j0
  · exact n10375_0_0j1
  · exact n10375_0_0j2
  · exact n10375_0_0j3
  · exact n10375_0_0j4
  · exact n10375_0_0j5
  · exact n10375_0_0j6
  · exact n10375_0_0j7
  · exact n10375_0_0j8
  · exact n10375_0_0j9
  · exact n10375_0_0j10
private theorem n10376_0_0j0 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t0
private theorem n10376_0_0j1 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t1
private theorem n10376_0_0j2 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t2
private theorem n10376_0_0j3 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t3
private theorem n10376_0_0j5 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t5
private theorem n10376_0_0j6 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10376_0_0v (fun _ => activeSpan137) n10376_0_0t6
private theorem n10376_0_0j7 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t7
private theorem n10376_0_0j8 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t8
private theorem n10376_0_0j9 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10376_0_0v (by simp) n10376_0_0t9
private theorem n10376_0_0j4 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10376_valid endpointValue10377_valid endpointPass10376_4
private theorem n10376_0_0j10 : SpanFeatureComponent (atomOwner ⟨10376,by decide⟩) 137 (⟨485053147,707788800,by decide,by decide⟩ : ℚ) (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10376_valid endpointValue10377_valid endpointPass10376_10
theorem atomReplay10376 : Numerics.SpanFeatureBounds (atomOwner ⟨10376,by decide⟩) (atomSpan ⟨10376,by decide⟩) (atomLeft ⟨10376,by decide⟩) (atomRight ⟨10376,by decide⟩) := by
  have hs : atomSpan ⟨10376,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10376,by decide⟩ = (⟨485053147,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10376,by decide⟩ = (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10376_0_0j0
  · exact n10376_0_0j1
  · exact n10376_0_0j2
  · exact n10376_0_0j3
  · exact n10376_0_0j4
  · exact n10376_0_0j5
  · exact n10376_0_0j6
  · exact n10376_0_0j7
  · exact n10376_0_0j8
  · exact n10376_0_0j9
  · exact n10376_0_0j10
private theorem n10377_0_0j0 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t0
private theorem n10377_0_0j1 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t1
private theorem n10377_0_0j2 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t2
private theorem n10377_0_0j3 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t3
private theorem n10377_0_0j5 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t5
private theorem n10377_0_0j6 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10377_0_0v (fun _ => activeSpan137) n10377_0_0t6
private theorem n10377_0_0j7 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t7
private theorem n10377_0_0j8 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t8
private theorem n10377_0_0j9 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10377_0_0v (by simp) n10377_0_0t9
private theorem n10377_0_0j4 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10377_valid endpointValue10378_valid endpointPass10377_4
private theorem n10377_0_0j10 : SpanFeatureComponent (atomOwner ⟨10377,by decide⟩) 137 (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10377_valid endpointValue10378_valid endpointPass10377_10
theorem atomReplay10377 : Numerics.SpanFeatureBounds (atomOwner ⟨10377,by decide⟩) (atomSpan ⟨10377,by decide⟩) (atomLeft ⟨10377,by decide⟩) (atomRight ⟨10377,by decide⟩) := by
  have hs : atomSpan ⟨10377,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10377,by decide⟩ = (⟨1149764041,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10377,by decide⟩ = (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10377_0_0j0
  · exact n10377_0_0j1
  · exact n10377_0_0j2
  · exact n10377_0_0j3
  · exact n10377_0_0j4
  · exact n10377_0_0j5
  · exact n10377_0_0j6
  · exact n10377_0_0j7
  · exact n10377_0_0j8
  · exact n10377_0_0j9
  · exact n10377_0_0j10
private theorem n10378_0_0j0 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t0
private theorem n10378_0_0j1 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t1
private theorem n10378_0_0j2 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t2
private theorem n10378_0_0j3 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t3
private theorem n10378_0_0j5 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t5
private theorem n10378_0_0j6 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10378_0_0v (fun _ => activeSpan137) n10378_0_0t6
private theorem n10378_0_0j7 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t7
private theorem n10378_0_0j8 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t8
private theorem n10378_0_0j9 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10378_0_0v (by simp) n10378_0_0t9
private theorem n10378_0_0j4 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10378_valid endpointValue10379_valid endpointPass10378_4
private theorem n10378_0_0j10 : SpanFeatureComponent (atomOwner ⟨10378,by decide⟩) 137 (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10378_valid endpointValue10379_valid endpointPass10378_10
theorem atomReplay10378 : Numerics.SpanFeatureBounds (atomOwner ⟨10378,by decide⟩) (atomSpan ⟨10378,by decide⟩) (atomLeft ⟨10378,by decide⟩) (atomRight ⟨10378,by decide⟩) := by
  have hs : atomSpan ⟨10378,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10378,by decide⟩ = (⟨3880482301,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10378,by decide⟩ = (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10378_0_0j0
  · exact n10378_0_0j1
  · exact n10378_0_0j2
  · exact n10378_0_0j3
  · exact n10378_0_0j4
  · exact n10378_0_0j5
  · exact n10378_0_0j6
  · exact n10378_0_0j7
  · exact n10378_0_0j8
  · exact n10378_0_0j9
  · exact n10378_0_0j10
private theorem n10379_0_0j0 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t0
private theorem n10379_0_0j1 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t1
private theorem n10379_0_0j2 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t2
private theorem n10379_0_0j3 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t3
private theorem n10379_0_0j5 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t5
private theorem n10379_0_0j6 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10379_0_0v (fun _ => activeSpan137) n10379_0_0t6
private theorem n10379_0_0j7 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t7
private theorem n10379_0_0j8 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t8
private theorem n10379_0_0j9 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10379_0_0v (by simp) n10379_0_0t9
private theorem n10379_0_0j4 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10379_valid endpointValue10380_valid endpointPass10379_4
private theorem n10379_0_0j10 : SpanFeatureComponent (atomOwner ⟨10379,by decide⟩) 137 (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) (⟨2245683,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10379_valid endpointValue10380_valid endpointPass10379_10
theorem atomReplay10379 : Numerics.SpanFeatureBounds (atomOwner ⟨10379,by decide⟩) (atomSpan ⟨10379,by decide⟩) (atomLeft ⟨10379,by decide⟩) (atomRight ⟨10379,by decide⟩) := by
  have hs : atomSpan ⟨10379,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10379,by decide⟩ = (⟨6208817861,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10379,by decide⟩ = (⟨2245683,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10379_0_0j0
  · exact n10379_0_0j1
  · exact n10379_0_0j2
  · exact n10379_0_0j3
  · exact n10379_0_0j4
  · exact n10379_0_0j5
  · exact n10379_0_0j6
  · exact n10379_0_0j7
  · exact n10379_0_0j8
  · exact n10379_0_0j9
  · exact n10379_0_0j10
private theorem n10380_0_0j0 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t0
private theorem n10380_0_0j1 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t1
private theorem n10380_0_0j2 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t2
private theorem n10380_0_0j3 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t3
private theorem n10380_0_0j5 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t5
private theorem n10380_0_0j6 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10380_0_0v (fun _ => activeSpan137) n10380_0_0t6
private theorem n10380_0_0j7 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t7
private theorem n10380_0_0j8 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t8
private theorem n10380_0_0j9 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10380_0_0v (by simp) n10380_0_0t9
private theorem n10380_0_0j4 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10380_valid endpointValue10381_valid endpointPass10380_4
private theorem n10380_0_0j10 : SpanFeatureComponent (atomOwner ⟨10380,by decide⟩) 137 (⟨2245683,3276800,by decide,by decide⟩ : ℚ) (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10380_valid endpointValue10381_valid endpointPass10380_10
theorem atomReplay10380 : Numerics.SpanFeatureBounds (atomOwner ⟨10380,by decide⟩) (atomSpan ⟨10380,by decide⟩) (atomLeft ⟨10380,by decide⟩) (atomRight ⟨10380,by decide⟩) := by
  have hs : atomSpan ⟨10380,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10380,by decide⟩ = (⟨2245683,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10380,by decide⟩ = (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10380_0_0j0
  · exact n10380_0_0j1
  · exact n10380_0_0j2
  · exact n10380_0_0j3
  · exact n10380_0_0j4
  · exact n10380_0_0j5
  · exact n10380_0_0j6
  · exact n10380_0_0j7
  · exact n10380_0_0j8
  · exact n10380_0_0j9
  · exact n10380_0_0j10
private theorem n10381_0_0j0 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t0
private theorem n10381_0_0j1 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t1
private theorem n10381_0_0j2 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t2
private theorem n10381_0_0j3 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t3
private theorem n10381_0_0j5 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t5
private theorem n10381_0_0j6 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10381_0_0v (fun _ => activeSpan137) n10381_0_0t6
private theorem n10381_0_0j7 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t7
private theorem n10381_0_0j8 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t8
private theorem n10381_0_0j9 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10381_0_0v (by simp) n10381_0_0t9
private theorem n10381_0_0j4 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10381_valid endpointValue10382_valid endpointPass10381_4
private theorem n10381_0_0j10 : SpanFeatureComponent (atomOwner ⟨10381,by decide⟩) 137 (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10381_valid endpointValue10382_valid endpointPass10381_10
theorem atomReplay10381 : Numerics.SpanFeatureBounds (atomOwner ⟨10381,by decide⟩) (atomSpan ⟨10381,by decide⟩) (atomLeft ⟨10381,by decide⟩) (atomRight ⟨10381,by decide⟩) := by
  have hs : atomSpan ⟨10381,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10381,by decide⟩ = (⟨31044555863,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10381,by decide⟩ = (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10381_0_0j0
  · exact n10381_0_0j1
  · exact n10381_0_0j2
  · exact n10381_0_0j3
  · exact n10381_0_0j4
  · exact n10381_0_0j5
  · exact n10381_0_0j6
  · exact n10381_0_0j7
  · exact n10381_0_0j8
  · exact n10381_0_0j9
  · exact n10381_0_0j10
private theorem n10382_0_0j0 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t0
private theorem n10382_0_0j1 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t1
private theorem n10382_0_0j2 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t2
private theorem n10382_0_0j3 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t3
private theorem n10382_0_0j5 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t5
private theorem n10382_0_0j6 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10382_0_0v (fun _ => activeSpan137) n10382_0_0t6
private theorem n10382_0_0j7 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t7
private theorem n10382_0_0j8 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t8
private theorem n10382_0_0j9 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10382_0_0v (by simp) n10382_0_0t9
private theorem n10382_0_0j4 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10382_valid endpointValue10383_valid endpointPass10382_4
private theorem n10382_0_0j10 : SpanFeatureComponent (atomOwner ⟨10382,by decide⟩) 137 (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10382_valid endpointValue10383_valid endpointPass10382_10
theorem atomReplay10382 : Numerics.SpanFeatureBounds (atomOwner ⟨10382,by decide⟩) (atomSpan ⟨10382,by decide⟩) (atomLeft ⟨10382,by decide⟩) (atomRight ⟨10382,by decide⟩) := by
  have hs : atomSpan ⟨10382,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10382,by decide⟩ = (⟨3880598939,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10382,by decide⟩ = (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10382_0_0j0
  · exact n10382_0_0j1
  · exact n10382_0_0j2
  · exact n10382_0_0j3
  · exact n10382_0_0j4
  · exact n10382_0_0j5
  · exact n10382_0_0j6
  · exact n10382_0_0j7
  · exact n10382_0_0j8
  · exact n10382_0_0j9
  · exact n10382_0_0j10
private theorem n10383_0_0j0 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t0
private theorem n10383_0_0j1 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t1
private theorem n10383_0_0j2 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t2
private theorem n10383_0_0j3 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t3
private theorem n10383_0_0j5 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t5
private theorem n10383_0_0j6 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10383_0_0v (fun _ => activeSpan137) n10383_0_0t6
private theorem n10383_0_0j7 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t7
private theorem n10383_0_0j8 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t8
private theorem n10383_0_0j9 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10383_0_0v (by simp) n10383_0_0t9
private theorem n10383_0_0j4 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10383_valid endpointValue10384_valid endpointPass10383_4
private theorem n10383_0_0j10 : SpanFeatureComponent (atomOwner ⟨10383,by decide⟩) 137 (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) (⟨97016461,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10383_valid endpointValue10384_valid endpointPass10383_10
theorem atomReplay10383 : Numerics.SpanFeatureBounds (atomOwner ⟨10383,by decide⟩) (atomSpan ⟨10383,by decide⟩) (atomLeft ⟨10383,by decide⟩) (atomRight ⟨10383,by decide⟩) := by
  have hs : atomSpan ⟨10383,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10383,by decide⟩ = (⟨1149815879,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10383,by decide⟩ = (⟨97016461,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10383_0_0j0
  · exact n10383_0_0j1
  · exact n10383_0_0j2
  · exact n10383_0_0j3
  · exact n10383_0_0j4
  · exact n10383_0_0j5
  · exact n10383_0_0j6
  · exact n10383_0_0j7
  · exact n10383_0_0j8
  · exact n10383_0_0j9
  · exact n10383_0_0j10
private theorem n10384_0_0j0 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t0
private theorem n10384_0_0j1 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t1
private theorem n10384_0_0j2 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t2
private theorem n10384_0_0j3 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t3
private theorem n10384_0_0j5 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t5
private theorem n10384_0_0j6 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10384_0_0v (fun _ => activeSpan137) n10384_0_0t6
private theorem n10384_0_0j7 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t7
private theorem n10384_0_0j8 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t8
private theorem n10384_0_0j9 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10384_0_0v (by simp) n10384_0_0t9
private theorem n10384_0_0j4 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10384_valid endpointValue10385_valid endpointPass10384_4
private theorem n10384_0_0j10 : SpanFeatureComponent (atomOwner ⟨10384,by decide⟩) 137 (⟨97016461,141557760,by decide,by decide⟩ : ℚ) (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10384_valid endpointValue10385_valid endpointPass10384_10
theorem atomReplay10384 : Numerics.SpanFeatureBounds (atomOwner ⟨10384,by decide⟩) (atomSpan ⟨10384,by decide⟩) (atomLeft ⟨10384,by decide⟩) (atomRight ⟨10384,by decide⟩) := by
  have hs : atomSpan ⟨10384,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10384,by decide⟩ = (⟨97016461,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10384,by decide⟩ = (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10384_0_0j0
  · exact n10384_0_0j1
  · exact n10384_0_0j2
  · exact n10384_0_0j3
  · exact n10384_0_0j4
  · exact n10384_0_0j5
  · exact n10384_0_0j6
  · exact n10384_0_0j7
  · exact n10384_0_0j8
  · exact n10384_0_0j9
  · exact n10384_0_0j10
private theorem n10385_0_0j0 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t0
private theorem n10385_0_0j1 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t1
private theorem n10385_0_0j2 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t2
private theorem n10385_0_0j3 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t3
private theorem n10385_0_0j5 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t5
private theorem n10385_0_0j6 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10385_0_0v (fun _ => activeSpan137) n10385_0_0t6
private theorem n10385_0_0j7 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t7
private theorem n10385_0_0j8 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t8
private theorem n10385_0_0j9 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10385_0_0v (by simp) n10385_0_0t9
private theorem n10385_0_0j4 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10385_valid endpointValue10386_valid endpointPass10385_4
private theorem n10385_0_0j10 : SpanFeatureComponent (atomOwner ⟨10385,by decide⟩) 137 (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) (⟨143730323,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10385_valid endpointValue10386_valid endpointPass10385_10
theorem atomReplay10385 : Numerics.SpanFeatureBounds (atomOwner ⟨10385,by decide⟩) (atomSpan ⟨10385,by decide⟩) (atomLeft ⟨10385,by decide⟩) (atomRight ⟨10385,by decide⟩) := by
  have hs : atomSpan ⟨10385,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10385,by decide⟩ = (⟨31045507867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10385,by decide⟩ = (⟨143730323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10385_0_0j0
  · exact n10385_0_0j1
  · exact n10385_0_0j2
  · exact n10385_0_0j3
  · exact n10385_0_0j4
  · exact n10385_0_0j5
  · exact n10385_0_0j6
  · exact n10385_0_0j7
  · exact n10385_0_0j8
  · exact n10385_0_0j9
  · exact n10385_0_0j10
private theorem n10386_0_0j0 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t0
private theorem n10386_0_0j1 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t1
private theorem n10386_0_0j2 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t2
private theorem n10386_0_0j3 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t3
private theorem n10386_0_0j5 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t5
private theorem n10386_0_0j6 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10386_0_0v (fun _ => activeSpan137) n10386_0_0t6
private theorem n10386_0_0j7 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t7
private theorem n10386_0_0j8 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t8
private theorem n10386_0_0j9 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10386_0_0v (by simp) n10386_0_0t9
private theorem n10386_0_0j4 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10386_valid endpointValue10387_valid endpointPass10386_4
private theorem n10386_0_0j10 : SpanFeatureComponent (atomOwner ⟨10386,by decide⟩) 137 (⟨143730323,209715200,by decide,by decide⟩ : ℚ) (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10386_valid endpointValue10387_valid endpointPass10386_10
theorem atomReplay10386 : Numerics.SpanFeatureBounds (atomOwner ⟨10386,by decide⟩) (atomSpan ⟨10386,by decide⟩) (atomLeft ⟨10386,by decide⟩) (atomRight ⟨10386,by decide⟩) := by
  have hs : atomSpan ⟨10386,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10386,by decide⟩ = (⟨143730323,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10386,by decide⟩ = (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10386_0_0j0
  · exact n10386_0_0j1
  · exact n10386_0_0j2
  · exact n10386_0_0j3
  · exact n10386_0_0j4
  · exact n10386_0_0j5
  · exact n10386_0_0j6
  · exact n10386_0_0j7
  · exact n10386_0_0j8
  · exact n10386_0_0j9
  · exact n10386_0_0j10
private theorem n10387_0_0j0 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t0
private theorem n10387_0_0j1 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t1
private theorem n10387_0_0j2 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t2
private theorem n10387_0_0j3 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t3
private theorem n10387_0_0j5 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t5
private theorem n10387_0_0j6 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10387_0_0v (fun _ => activeSpan137) n10387_0_0t6
private theorem n10387_0_0j7 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t7
private theorem n10387_0_0j8 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t8
private theorem n10387_0_0j9 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10387_0_0v (by simp) n10387_0_0t9
private theorem n10387_0_0j4 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10387_valid endpointValue10388_valid endpointPass10387_4
private theorem n10387_0_0j10 : SpanFeatureComponent (atomOwner ⟨10387,by decide⟩) 137 (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) (⟨3701,5400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10387_valid endpointValue10388_valid endpointPass10387_10
theorem atomReplay10387 : Numerics.SpanFeatureBounds (atomOwner ⟨10387,by decide⟩) (atomSpan ⟨10387,by decide⟩) (atomLeft ⟨10387,by decide⟩) (atomRight ⟨10387,by decide⟩) := by
  have hs : atomSpan ⟨10387,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10387,by decide⟩ = (⟨31045993217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10387,by decide⟩ = (⟨3701,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10387_0_0j0
  · exact n10387_0_0j1
  · exact n10387_0_0j2
  · exact n10387_0_0j3
  · exact n10387_0_0j4
  · exact n10387_0_0j5
  · exact n10387_0_0j6
  · exact n10387_0_0j7
  · exact n10387_0_0j8
  · exact n10387_0_0j9
  · exact n10387_0_0j10
private theorem n10388_0_0j0 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t0
private theorem n10388_0_0j1 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t1
private theorem n10388_0_0j2 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t2
private theorem n10388_0_0j3 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t3
private theorem n10388_0_0j5 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t5
private theorem n10388_0_0j6 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10388_0_0v (fun _ => activeSpan137) n10388_0_0t6
private theorem n10388_0_0j7 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t7
private theorem n10388_0_0j8 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t8
private theorem n10388_0_0j9 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10388_0_0v (by simp) n10388_0_0t9
private theorem n10388_0_0j4 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10388_valid endpointValue10389_valid endpointPass10388_4
private theorem n10388_0_0j10 : SpanFeatureComponent (atomOwner ⟨10388,by decide⟩) 137 (⟨3701,5400,by decide,by decide⟩ : ℚ) (⟨229973961,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10388_valid endpointValue10389_valid endpointPass10388_10
theorem atomReplay10388 : Numerics.SpanFeatureBounds (atomOwner ⟨10388,by decide⟩) (atomSpan ⟨10388,by decide⟩) (atomLeft ⟨10388,by decide⟩) (atomRight ⟨10388,by decide⟩) := by
  have hs : atomSpan ⟨10388,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10388,by decide⟩ = (⟨3701,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10388,by decide⟩ = (⟨229973961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10388_0_0j0
  · exact n10388_0_0j1
  · exact n10388_0_0j2
  · exact n10388_0_0j3
  · exact n10388_0_0j4
  · exact n10388_0_0j5
  · exact n10388_0_0j6
  · exact n10388_0_0j7
  · exact n10388_0_0j8
  · exact n10388_0_0j9
  · exact n10388_0_0j10
private theorem n10389_0_0j0 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t0
private theorem n10389_0_0j1 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t1
private theorem n10389_0_0j2 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t2
private theorem n10389_0_0j3 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t3
private theorem n10389_0_0j5 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t5
private theorem n10389_0_0j6 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10389_0_0v (fun _ => activeSpan137) n10389_0_0t6
private theorem n10389_0_0j7 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t7
private theorem n10389_0_0j8 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t8
private theorem n10389_0_0j9 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10389_0_0v (by simp) n10389_0_0t9
private theorem n10389_0_0j4 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10389_valid endpointValue10390_valid endpointPass10389_4
private theorem n10389_0_0j10 : SpanFeatureComponent (atomOwner ⟨10389,by decide⟩) 137 (⟨229973961,335544320,by decide,by decide⟩ : ℚ) (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10389_valid endpointValue10390_valid endpointPass10389_10
theorem atomReplay10389 : Numerics.SpanFeatureBounds (atomOwner ⟨10389,by decide⟩) (atomSpan ⟨10389,by decide⟩) (atomLeft ⟨10389,by decide⟩) (atomRight ⟨10389,by decide⟩) := by
  have hs : atomSpan ⟨10389,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10389,by decide⟩ = (⟨229973961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10389,by decide⟩ = (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10389_0_0j0
  · exact n10389_0_0j1
  · exact n10389_0_0j2
  · exact n10389_0_0j3
  · exact n10389_0_0j4
  · exact n10389_0_0j5
  · exact n10389_0_0j6
  · exact n10389_0_0j7
  · exact n10389_0_0j8
  · exact n10389_0_0j9
  · exact n10389_0_0j10
private theorem n10390_0_0j0 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t0
private theorem n10390_0_0j1 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t1
private theorem n10390_0_0j2 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t2
private theorem n10390_0_0j3 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t3
private theorem n10390_0_0j5 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t5
private theorem n10390_0_0j6 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10390_0_0v (fun _ => activeSpan137) n10390_0_0t6
private theorem n10390_0_0j7 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t7
private theorem n10390_0_0j8 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t8
private theorem n10390_0_0j9 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10390_0_0v (by simp) n10390_0_0t9
private theorem n10390_0_0j4 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10390_valid endpointValue10391_valid endpointPass10390_4
private theorem n10390_0_0j10 : SpanFeatureComponent (atomOwner ⟨10390,by decide⟩) 137 (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10390_valid endpointValue10391_valid endpointPass10390_10
theorem atomReplay10390 : Numerics.SpanFeatureBounds (atomOwner ⟨10390,by decide⟩) (atomSpan ⟨10390,by decide⟩) (atomLeft ⟨10390,by decide⟩) (atomRight ⟨10390,by decide⟩) := by
  have hs : atomSpan ⟨10390,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10390,by decide⟩ = (⟨3880841599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10390,by decide⟩ = (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10390_0_0j0
  · exact n10390_0_0j1
  · exact n10390_0_0j2
  · exact n10390_0_0j3
  · exact n10390_0_0j4
  · exact n10390_0_0j5
  · exact n10390_0_0j6
  · exact n10390_0_0j7
  · exact n10390_0_0j8
  · exact n10390_0_0j9
  · exact n10390_0_0j10
private theorem n10391_0_0j0 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t0
private theorem n10391_0_0j1 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t1
private theorem n10391_0_0j2 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t2
private theorem n10391_0_0j3 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t3
private theorem n10391_0_0j5 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t5
private theorem n10391_0_0j6 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10391_0_0v (fun _ => activeSpan137) n10391_0_0t6
private theorem n10391_0_0j7 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t7
private theorem n10391_0_0j8 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t8
private theorem n10391_0_0j9 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10391_0_0v (by simp) n10391_0_0t9
private theorem n10391_0_0j4 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10391_valid endpointValue10392_valid endpointPass10391_4
private theorem n10391_0_0j10 : SpanFeatureComponent (atomOwner ⟨10391,by decide⟩) 137 (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) (⟨17967149,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10391_valid endpointValue10392_valid endpointPass10391_10
theorem atomReplay10391 : Numerics.SpanFeatureBounds (atomOwner ⟨10391,by decide⟩) (atomSpan ⟨10391,by decide⟩) (atomLeft ⟨10391,by decide⟩) (atomRight ⟨10391,by decide⟩) := by
  have hs : atomSpan ⟨10391,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10391,by decide⟩ = (⟨31046982373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10391,by decide⟩ = (⟨17967149,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10391_0_0j0
  · exact n10391_0_0j1
  · exact n10391_0_0j2
  · exact n10391_0_0j3
  · exact n10391_0_0j4
  · exact n10391_0_0j5
  · exact n10391_0_0j6
  · exact n10391_0_0j7
  · exact n10391_0_0j8
  · exact n10391_0_0j9
  · exact n10391_0_0j10
private theorem n10392_0_0j0 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t0
private theorem n10392_0_0j1 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t1
private theorem n10392_0_0j2 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t2
private theorem n10392_0_0j3 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t3
private theorem n10392_0_0j5 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t5
private theorem n10392_0_0j6 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10392_0_0v (fun _ => activeSpan137) n10392_0_0t6
private theorem n10392_0_0j7 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t7
private theorem n10392_0_0j8 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t8
private theorem n10392_0_0j9 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10392_0_0v (by simp) n10392_0_0t9
private theorem n10392_0_0j4 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10392_valid endpointValue10393_valid endpointPass10392_4
private theorem n10392_0_0j10 : SpanFeatureComponent (atomOwner ⟨10392,by decide⟩) 137 (⟨17967149,26214400,by decide,by decide⟩ : ℚ) (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10392_valid endpointValue10393_valid endpointPass10392_10
theorem atomReplay10392 : Numerics.SpanFeatureBounds (atomOwner ⟨10392,by decide⟩) (atomSpan ⟨10392,by decide⟩) (atomLeft ⟨10392,by decide⟩) (atomRight ⟨10392,by decide⟩) := by
  have hs : atomSpan ⟨10392,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10392,by decide⟩ = (⟨17967149,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10392,by decide⟩ = (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10392_0_0j0
  · exact n10392_0_0j1
  · exact n10392_0_0j2
  · exact n10392_0_0j3
  · exact n10392_0_0j4
  · exact n10392_0_0j5
  · exact n10392_0_0j6
  · exact n10392_0_0j7
  · exact n10392_0_0j8
  · exact n10392_0_0j9
  · exact n10392_0_0j10
private theorem n10393_0_0j0 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t0
private theorem n10393_0_0j1 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t1
private theorem n10393_0_0j2 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t2
private theorem n10393_0_0j3 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t3
private theorem n10393_0_0j5 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t5
private theorem n10393_0_0j6 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10393_0_0v (fun _ => activeSpan137) n10393_0_0t6
private theorem n10393_0_0j7 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t7
private theorem n10393_0_0j8 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t8
private theorem n10393_0_0j9 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10393_0_0v (by simp) n10393_0_0t9
private theorem n10393_0_0j4 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10393_valid endpointValue10394_valid endpointPass10393_4
private theorem n10393_0_0j10 : SpanFeatureComponent (atomOwner ⟨10393,by decide⟩) 137 (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) (⟨155238701,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10393_valid endpointValue10394_valid endpointPass10393_10
theorem atomReplay10393 : Numerics.SpanFeatureBounds (atomOwner ⟨10393,by decide⟩) (atomSpan ⟨10393,by decide⟩) (atomLeft ⟨10393,by decide⟩) (atomRight ⟨10393,by decide⟩) := by
  have hs : atomSpan ⟨10393,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10393,by decide⟩ = (⟨31047486083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10393,by decide⟩ = (⟨155238701,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10393_0_0j0
  · exact n10393_0_0j1
  · exact n10393_0_0j2
  · exact n10393_0_0j3
  · exact n10393_0_0j4
  · exact n10393_0_0j5
  · exact n10393_0_0j6
  · exact n10393_0_0j7
  · exact n10393_0_0j8
  · exact n10393_0_0j9
  · exact n10393_0_0j10
private theorem n10394_0_0j0 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t0
private theorem n10394_0_0j1 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t1
private theorem n10394_0_0j2 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t2
private theorem n10394_0_0j3 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t3
private theorem n10394_0_0j5 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t5
private theorem n10394_0_0j6 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10394_0_0v (fun _ => activeSpan137) n10394_0_0t6
private theorem n10394_0_0j7 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t7
private theorem n10394_0_0j8 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t8
private theorem n10394_0_0j9 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10394_0_0v (by simp) n10394_0_0t9
private theorem n10394_0_0j4 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10394_valid endpointValue10395_valid endpointPass10394_4
private theorem n10394_0_0j10 : SpanFeatureComponent (atomOwner ⟨10394,by decide⟩) 137 (⟨155238701,226492416,by decide,by decide⟩ : ℚ) (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10394_valid endpointValue10395_valid endpointPass10394_10
theorem atomReplay10394 : Numerics.SpanFeatureBounds (atomOwner ⟨10394,by decide⟩) (atomSpan ⟨10394,by decide⟩) (atomLeft ⟨10394,by decide⟩) (atomRight ⟨10394,by decide⟩) := by
  have hs : atomSpan ⟨10394,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10394,by decide⟩ = (⟨155238701,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10394,by decide⟩ = (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10394_0_0j0
  · exact n10394_0_0j1
  · exact n10394_0_0j2
  · exact n10394_0_0j3
  · exact n10394_0_0j4
  · exact n10394_0_0j5
  · exact n10394_0_0j6
  · exact n10394_0_0j7
  · exact n10394_0_0j8
  · exact n10394_0_0j9
  · exact n10394_0_0j10
private theorem n10395_0_0j0 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t0
private theorem n10395_0_0j1 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t1
private theorem n10395_0_0j2 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t2
private theorem n10395_0_0j3 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t3
private theorem n10395_0_0j5 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t5
private theorem n10395_0_0j6 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10395_0_0v (fun _ => activeSpan137) n10395_0_0t6
private theorem n10395_0_0j7 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t7
private theorem n10395_0_0j8 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t8
private theorem n10395_0_0j9 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10395_0_0v (by simp) n10395_0_0t9
private theorem n10395_0_0j4 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10395_valid endpointValue10396_valid endpointPass10395_4
private theorem n10395_0_0j10 : SpanFeatureComponent (atomOwner ⟨10395,by decide⟩) 137 (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) (⟨60641119,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10395_valid endpointValue10396_valid endpointPass10395_10
theorem atomReplay10395 : Numerics.SpanFeatureBounds (atomOwner ⟨10395,by decide⟩) (atomSpan ⟨10395,by decide⟩) (atomLeft ⟨10395,by decide⟩) (atomRight ⟨10395,by decide⟩) := by
  have hs : atomSpan ⟨10395,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10395,by decide⟩ = (⟨1149925771,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10395,by decide⟩ = (⟨60641119,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10395_0_0j0
  · exact n10395_0_0j1
  · exact n10395_0_0j2
  · exact n10395_0_0j3
  · exact n10395_0_0j4
  · exact n10395_0_0j5
  · exact n10395_0_0j6
  · exact n10395_0_0j7
  · exact n10395_0_0j8
  · exact n10395_0_0j9
  · exact n10395_0_0j10
private theorem n10396_0_0j0 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t0
private theorem n10396_0_0j1 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t1
private theorem n10396_0_0j2 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t2
private theorem n10396_0_0j3 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t3
private theorem n10396_0_0j5 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t5
private theorem n10396_0_0j6 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10396_0_0v (fun _ => activeSpan137) n10396_0_0t6
private theorem n10396_0_0j7 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t7
private theorem n10396_0_0j8 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t8
private theorem n10396_0_0j9 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10396_0_0v (by simp) n10396_0_0t9
private theorem n10396_0_0j4 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10396_valid endpointValue10397_valid endpointPass10396_4
private theorem n10396_0_0j10 : SpanFeatureComponent (atomOwner ⟨10396,by decide⟩) 137 (⟨60641119,88473600,by decide,by decide⟩ : ℚ) (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10396_valid endpointValue10397_valid endpointPass10396_10
theorem atomReplay10396 : Numerics.SpanFeatureBounds (atomOwner ⟨10396,by decide⟩) (atomSpan ⟨10396,by decide⟩) (atomLeft ⟨10396,by decide⟩) (atomRight ⟨10396,by decide⟩) := by
  have hs : atomSpan ⟨10396,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10396,by decide⟩ = (⟨60641119,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10396,by decide⟩ = (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10396_0_0j0
  · exact n10396_0_0j1
  · exact n10396_0_0j2
  · exact n10396_0_0j3
  · exact n10396_0_0j4
  · exact n10396_0_0j5
  · exact n10396_0_0j6
  · exact n10396_0_0j7
  · exact n10396_0_0j8
  · exact n10396_0_0j9
  · exact n10396_0_0j10
private theorem n10397_0_0j0 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t0
private theorem n10397_0_0j1 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t1
private theorem n10397_0_0j2 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t2
private theorem n10397_0_0j3 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t3
private theorem n10397_0_0j5 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t5
private theorem n10397_0_0j6 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10397_0_0v (fun _ => activeSpan137) n10397_0_0t6
private theorem n10397_0_0j7 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t7
private theorem n10397_0_0j8 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t8
private theorem n10397_0_0j9 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10397_0_0v (by simp) n10397_0_0t9
private theorem n10397_0_0j4 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10397_valid endpointValue10398_valid endpointPass10397_4
private theorem n10397_0_0j10 : SpanFeatureComponent (atomOwner ⟨10397,by decide⟩) 137 (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) (⟨143744313,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10397_valid endpointValue10398_valid endpointPass10397_10
theorem atomReplay10397 : Numerics.SpanFeatureBounds (atomOwner ⟨10397,by decide⟩) (atomSpan ⟨10397,by decide⟩) (atomLeft ⟨10397,by decide⟩) (atomRight ⟨10397,by decide⟩) := by
  have hs : atomSpan ⟨10397,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10397,by decide⟩ = (⟨31048511527,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10397,by decide⟩ = (⟨143744313,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10397_0_0j0
  · exact n10397_0_0j1
  · exact n10397_0_0j2
  · exact n10397_0_0j3
  · exact n10397_0_0j4
  · exact n10397_0_0j5
  · exact n10397_0_0j6
  · exact n10397_0_0j7
  · exact n10397_0_0j8
  · exact n10397_0_0j9
  · exact n10397_0_0j10
private theorem n10398_0_0j0 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t0
private theorem n10398_0_0j1 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t1
private theorem n10398_0_0j2 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t2
private theorem n10398_0_0j3 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t3
private theorem n10398_0_0j5 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t5
private theorem n10398_0_0j6 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10398_0_0v (fun _ => activeSpan137) n10398_0_0t6
private theorem n10398_0_0j7 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t7
private theorem n10398_0_0j8 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t8
private theorem n10398_0_0j9 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10398_0_0v (by simp) n10398_0_0t9
private theorem n10398_0_0j4 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10398_valid endpointValue10399_valid endpointPass10398_4
private theorem n10398_0_0j10 : SpanFeatureComponent (atomOwner ⟨10398,by decide⟩) 137 (⟨143744313,209715200,by decide,by decide⟩ : ℚ) (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10398_valid endpointValue10399_valid endpointPass10398_10
theorem atomReplay10398 : Numerics.SpanFeatureBounds (atomOwner ⟨10398,by decide⟩) (atomSpan ⟨10398,by decide⟩) (atomLeft ⟨10398,by decide⟩) (atomRight ⟨10398,by decide⟩) := by
  have hs : atomSpan ⟨10398,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10398,by decide⟩ = (⟨143744313,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10398,by decide⟩ = (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10398_0_0j0
  · exact n10398_0_0j1
  · exact n10398_0_0j2
  · exact n10398_0_0j3
  · exact n10398_0_0j4
  · exact n10398_0_0j5
  · exact n10398_0_0j6
  · exact n10398_0_0j7
  · exact n10398_0_0j8
  · exact n10398_0_0j9
  · exact n10398_0_0j10
private theorem n10399_0_0j0 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t0
private theorem n10399_0_0j1 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t1
private theorem n10399_0_0j2 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t2
private theorem n10399_0_0j3 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t3
private theorem n10399_0_0j5 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t5
private theorem n10399_0_0j6 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10399_0_0v (fun _ => activeSpan137) n10399_0_0t6
private theorem n10399_0_0j7 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t7
private theorem n10399_0_0j8 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t8
private theorem n10399_0_0j9 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10399_0_0v (by simp) n10399_0_0t9
private theorem n10399_0_0j4 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10399_valid endpointValue10400_valid endpointPass10399_4
private theorem n10399_0_0j10 : SpanFeatureComponent (atomOwner ⟨10399,by decide⟩) 137 (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) (⟨485145253,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10399_valid endpointValue10400_valid endpointPass10399_10
theorem atomReplay10399 : Numerics.SpanFeatureBounds (atomOwner ⟨10399,by decide⟩) (atomSpan ⟨10399,by decide⟩) (atomLeft ⟨10399,by decide⟩) (atomRight ⟨10399,by decide⟩) := by
  have hs : atomSpan ⟨10399,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10399,by decide⟩ = (⟨6209806633,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10399,by decide⟩ = (⟨485145253,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10399_0_0j0
  · exact n10399_0_0j1
  · exact n10399_0_0j2
  · exact n10399_0_0j3
  · exact n10399_0_0j4
  · exact n10399_0_0j5
  · exact n10399_0_0j6
  · exact n10399_0_0j7
  · exact n10399_0_0j8
  · exact n10399_0_0j9
  · exact n10399_0_0j10

theorem replayPart324 : CoversIndices AtomReplayed 10368 10400 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10368 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10368
  · intro h
    exact atomReplay10369
  · intro h
    exact atomReplay10370
  · intro h
    exact atomReplay10371
  · intro h
    exact atomReplay10372
  · intro h
    exact atomReplay10373
  · intro h
    exact atomReplay10374
  · intro h
    exact atomReplay10375
  · intro h
    exact atomReplay10376
  · intro h
    exact atomReplay10377
  · intro h
    exact atomReplay10378
  · intro h
    exact atomReplay10379
  · intro h
    exact atomReplay10380
  · intro h
    exact atomReplay10381
  · intro h
    exact atomReplay10382
  · intro h
    exact atomReplay10383
  · intro h
    exact atomReplay10384
  · intro h
    exact atomReplay10385
  · intro h
    exact atomReplay10386
  · intro h
    exact atomReplay10387
  · intro h
    exact atomReplay10388
  · intro h
    exact atomReplay10389
  · intro h
    exact atomReplay10390
  · intro h
    exact atomReplay10391
  · intro h
    exact atomReplay10392
  · intro h
    exact atomReplay10393
  · intro h
    exact atomReplay10394
  · intro h
    exact atomReplay10395
  · intro h
    exact atomReplay10396
  · intro h
    exact atomReplay10397
  · intro h
    exact atomReplay10398
  · intro h
    exact atomReplay10399
end Frankl.CertificateFeature
