import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part270
import Frankl.CertificateFeatureReplay.Part268
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8640_0_0j0 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t0
private theorem n8640_0_0j1 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t1
private theorem n8640_0_0j2 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t2
private theorem n8640_0_0j3 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t3
private theorem n8640_0_0j5 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t5
private theorem n8640_0_0j6 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8640_0_0v (fun _ => activeSpan134) n8640_0_0t6
private theorem n8640_0_0j7 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t7
private theorem n8640_0_0j8 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t8
private theorem n8640_0_0j9 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8640_0_0v (by simp) n8640_0_0t9
private theorem n8640_0_0j4 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8640_valid endpointValue8641_valid endpointPass8640_4
private theorem n8640_0_0j10 : SpanFeatureComponent (atomOwner ⟨8640,by decide⟩) 134 (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) (⟨17573933,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8640_valid endpointValue8641_valid endpointPass8640_10
theorem atomReplay8640 : Numerics.SpanFeatureBounds (atomOwner ⟨8640,by decide⟩) (atomSpan ⟨8640,by decide⟩) (atomLeft ⟨8640,by decide⟩) (atomRight ⟨8640,by decide⟩) := by
  have hs : atomSpan ⟨8640,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8640,by decide⟩ = (⟨1214700205,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8640,by decide⟩ = (⟨17573933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8640_0_0j0
  · exact n8640_0_0j1
  · exact n8640_0_0j2
  · exact n8640_0_0j3
  · exact n8640_0_0j4
  · exact n8640_0_0j5
  · exact n8640_0_0j6
  · exact n8640_0_0j7
  · exact n8640_0_0j8
  · exact n8640_0_0j9
  · exact n8640_0_0j10
private theorem n8641_0_0j0 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t0
private theorem n8641_0_0j1 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t1
private theorem n8641_0_0j2 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t2
private theorem n8641_0_0j3 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t3
private theorem n8641_0_0j5 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t5
private theorem n8641_0_0j6 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8641_0_0v (fun _ => activeSpan134) n8641_0_0t6
private theorem n8641_0_0j7 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t7
private theorem n8641_0_0j8 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t8
private theorem n8641_0_0j9 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8641_0_0v (by simp) n8641_0_0t9
private theorem n8641_0_0j4 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8641_valid endpointValue8642_valid endpointPass8641_4
private theorem n8641_0_0j10 : SpanFeatureComponent (atomOwner ⟨8641,by decide⟩) 134 (⟨17573933,26214400,by decide,by decide⟩ : ℚ) (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8641_valid endpointValue8642_valid endpointPass8641_10
theorem atomReplay8641 : Numerics.SpanFeatureBounds (atomOwner ⟨8641,by decide⟩) (atomSpan ⟨8641,by decide⟩) (atomLeft ⟨8641,by decide⟩) (atomRight ⟨8641,by decide⟩) := by
  have hs : atomSpan ⟨8641,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8641,by decide⟩ = (⟨17573933,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8641,by decide⟩ = (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8641_0_0j0
  · exact n8641_0_0j1
  · exact n8641_0_0j2
  · exact n8641_0_0j3
  · exact n8641_0_0j4
  · exact n8641_0_0j5
  · exact n8641_0_0j6
  · exact n8641_0_0j7
  · exact n8641_0_0j8
  · exact n8641_0_0j9
  · exact n8641_0_0j10
private theorem n8642_0_0j0 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t0
private theorem n8642_0_0j1 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t1
private theorem n8642_0_0j2 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t2
private theorem n8642_0_0j3 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t3
private theorem n8642_0_0j5 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t5
private theorem n8642_0_0j6 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8642_0_0v (fun _ => activeSpan134) n8642_0_0t6
private theorem n8642_0_0j7 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t7
private theorem n8642_0_0j8 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t8
private theorem n8642_0_0j9 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8642_0_0v (by simp) n8642_0_0t9
private theorem n8642_0_0j4 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8642_valid endpointValue8643_valid endpointPass8642_4
private theorem n8642_0_0j10 : SpanFeatureComponent (atomOwner ⟨8642,by decide⟩) 134 (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8642_valid endpointValue8643_valid endpointPass8642_10
theorem atomReplay8642 : Numerics.SpanFeatureBounds (atomOwner ⟨8642,by decide⟩) (atomSpan ⟨8642,by decide⟩) (atomLeft ⟨8642,by decide⟩) (atomRight ⟨8642,by decide⟩) := by
  have hs : atomSpan ⟨8642,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8642,by decide⟩ = (⟨6073601767,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8642,by decide⟩ = (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8642_0_0j0
  · exact n8642_0_0j1
  · exact n8642_0_0j2
  · exact n8642_0_0j3
  · exact n8642_0_0j4
  · exact n8642_0_0j5
  · exact n8642_0_0j6
  · exact n8642_0_0j7
  · exact n8642_0_0j8
  · exact n8642_0_0j9
  · exact n8642_0_0j10
private theorem n8643_0_0j0 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t0
private theorem n8643_0_0j1 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t1
private theorem n8643_0_0j2 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t2
private theorem n8643_0_0j3 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t3
private theorem n8643_0_0j5 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t5
private theorem n8643_0_0j6 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8643_0_0v (fun _ => activeSpan134) n8643_0_0t6
private theorem n8643_0_0j7 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t7
private theorem n8643_0_0j8 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t8
private theorem n8643_0_0j9 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8643_0_0v (by simp) n8643_0_0t9
private theorem n8643_0_0j4 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8643_valid endpointValue8644_valid endpointPass8643_4
private theorem n8643_0_0j10 : SpanFeatureComponent (atomOwner ⟨8643,by decide⟩) 134 (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8643_valid endpointValue8644_valid endpointPass8643_10
theorem atomReplay8643 : Numerics.SpanFeatureBounds (atomOwner ⟨8643,by decide⟩) (atomSpan ⟨8643,by decide⟩) (atomLeft ⟨8643,by decide⟩) (atomRight ⟨8643,by decide⟩) := by
  have hs : atomSpan ⟨8643,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8643,by decide⟩ = (⟨3796032869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8643,by decide⟩ = (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8643_0_0j0
  · exact n8643_0_0j1
  · exact n8643_0_0j2
  · exact n8643_0_0j3
  · exact n8643_0_0j4
  · exact n8643_0_0j5
  · exact n8643_0_0j6
  · exact n8643_0_0j7
  · exact n8643_0_0j8
  · exact n8643_0_0j9
  · exact n8643_0_0j10
private theorem n8644_0_0j0 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t0
private theorem n8644_0_0j1 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t1
private theorem n8644_0_0j2 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t2
private theorem n8644_0_0j3 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t3
private theorem n8644_0_0j5 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t5
private theorem n8644_0_0j6 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8644_0_0v (fun _ => activeSpan134) n8644_0_0t6
private theorem n8644_0_0j7 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t7
private theorem n8644_0_0j8 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t8
private theorem n8644_0_0j9 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8644_0_0v (by simp) n8644_0_0t9
private theorem n8644_0_0j4 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8644_valid endpointValue8645_valid endpointPass8644_4
private theorem n8644_0_0j10 : SpanFeatureComponent (atomOwner ⟨8644,by decide⟩) 134 (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) (⟨11862803,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8644_valid endpointValue8645_valid endpointPass8644_10
theorem atomReplay8644 : Numerics.SpanFeatureBounds (atomOwner ⟨8644,by decide⟩) (atomSpan ⟨8644,by decide⟩) (atomLeft ⟨8644,by decide⟩) (atomRight ⟨8644,by decide⟩) := by
  have hs : atomSpan ⟨8644,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8644,by decide⟩ = (⟨1124759947,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8644,by decide⟩ = (⟨11862803,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8644_0_0j0
  · exact n8644_0_0j1
  · exact n8644_0_0j2
  · exact n8644_0_0j3
  · exact n8644_0_0j4
  · exact n8644_0_0j5
  · exact n8644_0_0j6
  · exact n8644_0_0j7
  · exact n8644_0_0j8
  · exact n8644_0_0j9
  · exact n8644_0_0j10
private theorem n8645_0_0j0 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t0
private theorem n8645_0_0j1 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t1
private theorem n8645_0_0j2 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t2
private theorem n8645_0_0j3 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t3
private theorem n8645_0_0j5 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t5
private theorem n8645_0_0j6 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8645_0_0v (fun _ => activeSpan134) n8645_0_0t6
private theorem n8645_0_0j7 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t7
private theorem n8645_0_0j8 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t8
private theorem n8645_0_0j9 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8645_0_0v (by simp) n8645_0_0t9
private theorem n8645_0_0j4 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8645_valid endpointValue8646_valid endpointPass8645_4
private theorem n8645_0_0j10 : SpanFeatureComponent (atomOwner ⟨8645,by decide⟩) 134 (⟨11862803,17694720,by decide,by decide⟩ : ℚ) (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8645_valid endpointValue8646_valid endpointPass8645_10
theorem atomReplay8645 : Numerics.SpanFeatureBounds (atomOwner ⟨8645,by decide⟩) (atomSpan ⟨8645,by decide⟩) (atomLeft ⟨8645,by decide⟩) (atomRight ⟨8645,by decide⟩) := by
  have hs : atomSpan ⟨8645,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8645,by decide⟩ = (⟨11862803,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8645,by decide⟩ = (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8645_0_0j0
  · exact n8645_0_0j1
  · exact n8645_0_0j2
  · exact n8645_0_0j3
  · exact n8645_0_0j4
  · exact n8645_0_0j5
  · exact n8645_0_0j6
  · exact n8645_0_0j7
  · exact n8645_0_0j8
  · exact n8645_0_0j9
  · exact n8645_0_0j10
private theorem n8646_0_0j0 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t0
private theorem n8646_0_0j1 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t1
private theorem n8646_0_0j2 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t2
private theorem n8646_0_0j3 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t3
private theorem n8646_0_0j5 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t5
private theorem n8646_0_0j6 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8646_0_0v (fun _ => activeSpan134) n8646_0_0t6
private theorem n8646_0_0j7 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t7
private theorem n8646_0_0j8 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t8
private theorem n8646_0_0j9 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8646_0_0v (by simp) n8646_0_0t9
private theorem n8646_0_0j4 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8646_valid endpointValue8647_valid endpointPass8646_4
private theorem n8646_0_0j10 : SpanFeatureComponent (atomOwner ⟨8646,by decide⟩) 134 (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) (⟨28119717,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8646_valid endpointValue8647_valid endpointPass8646_10
theorem atomReplay8646 : Numerics.SpanFeatureBounds (atomOwner ⟨8646,by decide⟩) (atomSpan ⟨8646,by decide⟩) (atomLeft ⟨8646,by decide⟩) (atomRight ⟨8646,by decide⟩) := by
  have hs : atomSpan ⟨8646,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8646,by decide⟩ = (⟨30369034279,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8646,by decide⟩ = (⟨28119717,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8646_0_0j0
  · exact n8646_0_0j1
  · exact n8646_0_0j2
  · exact n8646_0_0j3
  · exact n8646_0_0j4
  · exact n8646_0_0j5
  · exact n8646_0_0j6
  · exact n8646_0_0j7
  · exact n8646_0_0j8
  · exact n8646_0_0j9
  · exact n8646_0_0j10
private theorem n8647_0_0j0 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t0
private theorem n8647_0_0j1 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t1
private theorem n8647_0_0j2 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t2
private theorem n8647_0_0j3 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t3
private theorem n8647_0_0j5 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t5
private theorem n8647_0_0j6 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8647_0_0v (fun _ => activeSpan134) n8647_0_0t6
private theorem n8647_0_0j7 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t7
private theorem n8647_0_0j8 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t8
private theorem n8647_0_0j9 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8647_0_0v (by simp) n8647_0_0t9
private theorem n8647_0_0j4 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8647_valid endpointValue8648_valid endpointPass8647_4
private theorem n8647_0_0j10 : SpanFeatureComponent (atomOwner ⟨8647,by decide⟩) 134 (⟨28119717,41943040,by decide,by decide⟩ : ℚ) (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8647_valid endpointValue8648_valid endpointPass8647_10
theorem atomReplay8647 : Numerics.SpanFeatureBounds (atomOwner ⟨8647,by decide⟩) (atomSpan ⟨8647,by decide⟩) (atomLeft ⟨8647,by decide⟩) (atomRight ⟨8647,by decide⟩) := by
  have hs : atomSpan ⟨8647,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8647,by decide⟩ = (⟨28119717,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8647,by decide⟩ = (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8647_0_0j0
  · exact n8647_0_0j1
  · exact n8647_0_0j2
  · exact n8647_0_0j3
  · exact n8647_0_0j4
  · exact n8647_0_0j5
  · exact n8647_0_0j6
  · exact n8647_0_0j7
  · exact n8647_0_0j8
  · exact n8647_0_0j9
  · exact n8647_0_0j10
private theorem n8648_0_0j0 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t0
private theorem n8648_0_0j1 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t1
private theorem n8648_0_0j2 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t2
private theorem n8648_0_0j3 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t3
private theorem n8648_0_0j5 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t5
private theorem n8648_0_0j6 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8648_0_0v (fun _ => activeSpan134) n8648_0_0t6
private theorem n8648_0_0j7 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t7
private theorem n8648_0_0j8 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t8
private theorem n8648_0_0j9 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8648_0_0v (by simp) n8648_0_0t9
private theorem n8648_0_0j4 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8648_valid endpointValue8649_valid endpointPass8648_4
private theorem n8648_0_0j10 : SpanFeatureComponent (atomOwner ⟨8648,by decide⟩) 134 (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) (⟨474528421,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8648_valid endpointValue8649_valid endpointPass8648_10
theorem atomReplay8648 : Numerics.SpanFeatureBounds (atomOwner ⟨8648,by decide⟩) (atomSpan ⟨8648,by decide⟩) (atomLeft ⟨8648,by decide⟩) (atomRight ⟨8648,by decide⟩) := by
  have hs : atomSpan ⟨8648,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8648,by decide⟩ = (⟨30369555917,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8648,by decide⟩ = (⟨474528421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8648_0_0j0
  · exact n8648_0_0j1
  · exact n8648_0_0j2
  · exact n8648_0_0j3
  · exact n8648_0_0j4
  · exact n8648_0_0j5
  · exact n8648_0_0j6
  · exact n8648_0_0j7
  · exact n8648_0_0j8
  · exact n8648_0_0j9
  · exact n8648_0_0j10
private theorem n8649_0_0j0 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t0
private theorem n8649_0_0j1 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t1
private theorem n8649_0_0j2 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t2
private theorem n8649_0_0j3 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t3
private theorem n8649_0_0j5 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t5
private theorem n8649_0_0j6 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8649_0_0v (fun _ => activeSpan134) n8649_0_0t6
private theorem n8649_0_0j7 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t7
private theorem n8649_0_0j8 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t8
private theorem n8649_0_0j9 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8649_0_0v (by simp) n8649_0_0t9
private theorem n8649_0_0j4 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8649_valid endpointValue8650_valid endpointPass8649_4
private theorem n8649_0_0j10 : SpanFeatureComponent (atomOwner ⟨8649,by decide⟩) 134 (⟨474528421,707788800,by decide,by decide⟩ : ℚ) (⟨224963581,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8649_valid endpointValue8650_valid endpointPass8649_10
theorem atomReplay8649 : Numerics.SpanFeatureBounds (atomOwner ⟨8649,by decide⟩) (atomSpan ⟨8649,by decide⟩) (atomLeft ⟨8649,by decide⟩) (atomRight ⟨8649,by decide⟩) := by
  have hs : atomSpan ⟨8649,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8649,by decide⟩ = (⟨474528421,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8649,by decide⟩ = (⟨224963581,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8649_0_0j0
  · exact n8649_0_0j1
  · exact n8649_0_0j2
  · exact n8649_0_0j3
  · exact n8649_0_0j4
  · exact n8649_0_0j5
  · exact n8649_0_0j6
  · exact n8649_0_0j7
  · exact n8649_0_0j8
  · exact n8649_0_0j9
  · exact n8649_0_0j10
private theorem n8650_0_0j0 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t0
private theorem n8650_0_0j1 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t1
private theorem n8650_0_0j2 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t2
private theorem n8650_0_0j3 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t3
private theorem n8650_0_0j5 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t5
private theorem n8650_0_0j6 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8650_0_0v (fun _ => activeSpan134) n8650_0_0t6
private theorem n8650_0_0j7 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t7
private theorem n8650_0_0j8 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t8
private theorem n8650_0_0j9 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8650_0_0v (by simp) n8650_0_0t9
private theorem n8650_0_0j4 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8650_valid endpointValue8651_valid endpointPass8650_4
private theorem n8650_0_0j10 : SpanFeatureComponent (atomOwner ⟨8650,by decide⟩) 134 (⟨224963581,335544320,by decide,by decide⟩ : ℚ) (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8650_valid endpointValue8651_valid endpointPass8650_10
theorem atomReplay8650 : Numerics.SpanFeatureBounds (atomOwner ⟨8650,by decide⟩) (atomSpan ⟨8650,by decide⟩) (atomLeft ⟨8650,by decide⟩) (atomRight ⟨8650,by decide⟩) := by
  have hs : atomSpan ⟨8650,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8650,by decide⟩ = (⟨224963581,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8650,by decide⟩ = (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8650_0_0j0
  · exact n8650_0_0j1
  · exact n8650_0_0j2
  · exact n8650_0_0j3
  · exact n8650_0_0j4
  · exact n8650_0_0j5
  · exact n8650_0_0j6
  · exact n8650_0_0j7
  · exact n8650_0_0j8
  · exact n8650_0_0j9
  · exact n8650_0_0j10
private theorem n8651_0_0j0 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t0
private theorem n8651_0_0j1 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t1
private theorem n8651_0_0j2 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t2
private theorem n8651_0_0j3 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t3
private theorem n8651_0_0j5 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t5
private theorem n8651_0_0j6 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8651_0_0v (fun _ => activeSpan134) n8651_0_0t6
private theorem n8651_0_0j7 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t7
private theorem n8651_0_0j8 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t8
private theorem n8651_0_0j9 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8651_0_0v (by simp) n8651_0_0t9
private theorem n8651_0_0j4 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8651_valid endpointValue8652_valid endpointPass8651_4
private theorem n8651_0_0j10 : SpanFeatureComponent (atomOwner ⟨8651,by decide⟩) 134 (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8651_valid endpointValue8652_valid endpointPass8651_10
theorem atomReplay8651 : Numerics.SpanFeatureBounds (atomOwner ⟨8651,by decide⟩) (atomSpan ⟨8651,by decide⟩) (atomLeft ⟨8651,by decide⟩) (atomRight ⟨8651,by decide⟩) := by
  have hs : atomSpan ⟨8651,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8651,by decide⟩ = (⟨3796293673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8651,by decide⟩ = (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8651_0_0j0
  · exact n8651_0_0j1
  · exact n8651_0_0j2
  · exact n8651_0_0j3
  · exact n8651_0_0j4
  · exact n8651_0_0j5
  · exact n8651_0_0j6
  · exact n8651_0_0j7
  · exact n8651_0_0j8
  · exact n8651_0_0j9
  · exact n8651_0_0j10
private theorem n8652_0_0j0 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t0
private theorem n8652_0_0j1 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t1
private theorem n8652_0_0j2 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t2
private theorem n8652_0_0j3 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t3
private theorem n8652_0_0j5 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t5
private theorem n8652_0_0j6 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8652_0_0v (fun _ => activeSpan134) n8652_0_0t6
private theorem n8652_0_0j7 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t7
private theorem n8652_0_0j8 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t8
private theorem n8652_0_0j9 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8652_0_0v (by simp) n8652_0_0t9
private theorem n8652_0_0j4 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8652_valid endpointValue8653_valid endpointPass8652_4
private theorem n8652_0_0j10 : SpanFeatureComponent (atomOwner ⟨8652,by decide⟩) 134 (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) (⟨274621,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8652_valid endpointValue8653_valid endpointPass8652_10
theorem atomReplay8652 : Numerics.SpanFeatureBounds (atomOwner ⟨8652,by decide⟩) (atomSpan ⟨8652,by decide⟩) (atomLeft ⟨8652,by decide⟩) (atomRight ⟨8652,by decide⟩) := by
  have hs : atomSpan ⟨8652,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8652,by decide⟩ = (⟨6074123357,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8652,by decide⟩ = (⟨274621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8652_0_0j0
  · exact n8652_0_0j1
  · exact n8652_0_0j2
  · exact n8652_0_0j3
  · exact n8652_0_0j4
  · exact n8652_0_0j5
  · exact n8652_0_0j6
  · exact n8652_0_0j7
  · exact n8652_0_0j8
  · exact n8652_0_0j9
  · exact n8652_0_0j10
private theorem n8653_0_0j0 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t0
private theorem n8653_0_0j1 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t1
private theorem n8653_0_0j2 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t2
private theorem n8653_0_0j3 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t3
private theorem n8653_0_0j5 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t5
private theorem n8653_0_0j6 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8653_0_0v (fun _ => activeSpan134) n8653_0_0t6
private theorem n8653_0_0j7 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t7
private theorem n8653_0_0j8 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t8
private theorem n8653_0_0j9 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8653_0_0v (by simp) n8653_0_0t9
private theorem n8653_0_0j4 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8653_valid endpointValue8654_valid endpointPass8653_4
private theorem n8653_0_0j10 : SpanFeatureComponent (atomOwner ⟨8653,by decide⟩) 134 (⟨274621,409600,by decide,by decide⟩ : ℚ) (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8653_valid endpointValue8654_valid endpointPass8653_10
theorem atomReplay8653 : Numerics.SpanFeatureBounds (atomOwner ⟨8653,by decide⟩) (atomSpan ⟨8653,by decide⟩) (atomLeft ⟨8653,by decide⟩) (atomRight ⟨8653,by decide⟩) := by
  have hs : atomSpan ⟨8653,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8653,by decide⟩ = (⟨274621,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8653,by decide⟩ = (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8653_0_0j0
  · exact n8653_0_0j1
  · exact n8653_0_0j2
  · exact n8653_0_0j3
  · exact n8653_0_0j4
  · exact n8653_0_0j5
  · exact n8653_0_0j6
  · exact n8653_0_0j7
  · exact n8653_0_0j8
  · exact n8653_0_0j9
  · exact n8653_0_0j10
private theorem n8654_0_0j0 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t0
private theorem n8654_0_0j1 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t1
private theorem n8654_0_0j2 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t2
private theorem n8654_0_0j3 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t3
private theorem n8654_0_0j5 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t5
private theorem n8654_0_0j6 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8654_0_0v (fun _ => activeSpan134) n8654_0_0t6
private theorem n8654_0_0j7 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t7
private theorem n8654_0_0j8 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t8
private theorem n8654_0_0j9 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8654_0_0v (by simp) n8654_0_0t9
private theorem n8654_0_0j4 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8654_valid endpointValue8655_valid endpointPass8654_4
private theorem n8654_0_0j10 : SpanFeatureComponent (atomOwner ⟨8654,by decide⟩) 134 (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8654_valid endpointValue8655_valid endpointPass8654_10
theorem atomReplay8654 : Numerics.SpanFeatureBounds (atomOwner ⟨8654,by decide⟩) (atomSpan ⟨8654,by decide⟩) (atomLeft ⟨8654,by decide⟩) (atomRight ⟨8654,by decide⟩) := by
  have hs : atomSpan ⟨8654,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8654,by decide⟩ = (⟨30371155919,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8654,by decide⟩ = (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8654_0_0j0
  · exact n8654_0_0j1
  · exact n8654_0_0j2
  · exact n8654_0_0j3
  · exact n8654_0_0j4
  · exact n8654_0_0j5
  · exact n8654_0_0j6
  · exact n8654_0_0j7
  · exact n8654_0_0j8
  · exact n8654_0_0j9
  · exact n8654_0_0j10
private theorem n8655_0_0j0 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t0
private theorem n8655_0_0j1 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t1
private theorem n8655_0_0j2 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t2
private theorem n8655_0_0j3 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t3
private theorem n8655_0_0j5 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t5
private theorem n8655_0_0j6 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8655_0_0v (fun _ => activeSpan134) n8655_0_0t6
private theorem n8655_0_0j7 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t7
private theorem n8655_0_0j8 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t8
private theorem n8655_0_0j9 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8655_0_0v (by simp) n8655_0_0t9
private theorem n8655_0_0j4 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8655_valid endpointValue8656_valid endpointPass8655_4
private theorem n8655_0_0j10 : SpanFeatureComponent (atomOwner ⟨8655,by decide⟩) 134 (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8655_valid endpointValue8656_valid endpointPass8655_10
theorem atomReplay8655 : Numerics.SpanFeatureBounds (atomOwner ⟨8655,by decide⟩) (atomSpan ⟨8655,by decide⟩) (atomLeft ⟨8655,by decide⟩) (atomRight ⟨8655,by decide⟩) := by
  have hs : atomSpan ⟨8655,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8655,by decide⟩ = (⟨759285691,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8655,by decide⟩ = (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8655_0_0j0
  · exact n8655_0_0j1
  · exact n8655_0_0j2
  · exact n8655_0_0j3
  · exact n8655_0_0j4
  · exact n8655_0_0j5
  · exact n8655_0_0j6
  · exact n8655_0_0j7
  · exact n8655_0_0j8
  · exact n8655_0_0j9
  · exact n8655_0_0j10
private theorem n8656_0_0j0 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t0
private theorem n8656_0_0j1 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t1
private theorem n8656_0_0j2 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t2
private theorem n8656_0_0j3 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t3
private theorem n8656_0_0j5 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t5
private theorem n8656_0_0j6 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8656_0_0v (fun _ => activeSpan134) n8656_0_0t6
private theorem n8656_0_0j7 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t7
private theorem n8656_0_0j8 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t8
private theorem n8656_0_0j9 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8656_0_0v (by simp) n8656_0_0t9
private theorem n8656_0_0j4 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8656_valid endpointValue8657_valid endpointPass8656_4
private theorem n8656_0_0j10 : SpanFeatureComponent (atomOwner ⟨8656,by decide⟩) 134 (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) (⟨94912423,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8656_valid endpointValue8657_valid endpointPass8656_10
theorem atomReplay8656 : Numerics.SpanFeatureBounds (atomOwner ⟨8656,by decide⟩) (atomSpan ⟨8656,by decide⟩) (atomLeft ⟨8656,by decide⟩) (atomRight ⟨8656,by decide⟩) := by
  have hs : atomSpan ⟨8656,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8656,by decide⟩ = (⟨1124877807,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8656,by decide⟩ = (⟨94912423,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8656_0_0j0
  · exact n8656_0_0j1
  · exact n8656_0_0j2
  · exact n8656_0_0j3
  · exact n8656_0_0j4
  · exact n8656_0_0j5
  · exact n8656_0_0j6
  · exact n8656_0_0j7
  · exact n8656_0_0j8
  · exact n8656_0_0j9
  · exact n8656_0_0j10
private theorem n8657_0_0j0 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t0
private theorem n8657_0_0j1 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t1
private theorem n8657_0_0j2 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t2
private theorem n8657_0_0j3 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t3
private theorem n8657_0_0j5 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t5
private theorem n8657_0_0j6 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8657_0_0v (fun _ => activeSpan134) n8657_0_0t6
private theorem n8657_0_0j7 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t7
private theorem n8657_0_0j8 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t8
private theorem n8657_0_0j9 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8657_0_0v (by simp) n8657_0_0t9
private theorem n8657_0_0j4 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8657_valid endpointValue8658_valid endpointPass8657_4
private theorem n8657_0_0j10 : SpanFeatureComponent (atomOwner ⟨8657,by decide⟩) 134 (⟨94912423,141557760,by decide,by decide⟩ : ℚ) (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8657_valid endpointValue8658_valid endpointPass8657_10
theorem atomReplay8657 : Numerics.SpanFeatureBounds (atomOwner ⟨8657,by decide⟩) (atomSpan ⟨8657,by decide⟩) (atomLeft ⟨8657,by decide⟩) (atomRight ⟨8657,by decide⟩) := by
  have hs : atomSpan ⟨8657,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8657,by decide⟩ = (⟨94912423,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8657,by decide⟩ = (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8657_0_0j0
  · exact n8657_0_0j1
  · exact n8657_0_0j2
  · exact n8657_0_0j3
  · exact n8657_0_0j4
  · exact n8657_0_0j5
  · exact n8657_0_0j6
  · exact n8657_0_0j7
  · exact n8657_0_0j8
  · exact n8657_0_0j9
  · exact n8657_0_0j10
private theorem n8658_0_0j0 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t0
private theorem n8658_0_0j1 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t1
private theorem n8658_0_0j2 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t2
private theorem n8658_0_0j3 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t3
private theorem n8658_0_0j5 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t5
private theorem n8658_0_0j6 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8658_0_0v (fun _ => activeSpan134) n8658_0_0t6
private theorem n8658_0_0j7 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t7
private theorem n8658_0_0j8 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t8
private theorem n8658_0_0j9 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8658_0_0v (by simp) n8658_0_0t9
private theorem n8658_0_0j4 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8658_valid endpointValue8659_valid endpointPass8658_4
private theorem n8658_0_0j10 : SpanFeatureComponent (atomOwner ⟨8658,by decide⟩) 134 (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) (⟨140613559,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8658_valid endpointValue8659_valid endpointPass8658_10
theorem atomReplay8658 : Numerics.SpanFeatureBounds (atomOwner ⟨8658,by decide⟩) (atomSpan ⟨8658,by decide⟩) (atomLeft ⟨8658,by decide⟩) (atomRight ⟨8658,by decide⟩) := by
  have hs : atomSpan ⟨8658,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8658,by decide⟩ = (⟨30372251347,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8658,by decide⟩ = (⟨140613559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8658_0_0j0
  · exact n8658_0_0j1
  · exact n8658_0_0j2
  · exact n8658_0_0j3
  · exact n8658_0_0j4
  · exact n8658_0_0j5
  · exact n8658_0_0j6
  · exact n8658_0_0j7
  · exact n8658_0_0j8
  · exact n8658_0_0j9
  · exact n8658_0_0j10
private theorem n8659_0_0j0 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t0
private theorem n8659_0_0j1 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t1
private theorem n8659_0_0j2 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t2
private theorem n8659_0_0j3 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t3
private theorem n8659_0_0j5 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t5
private theorem n8659_0_0j6 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8659_0_0v (fun _ => activeSpan134) n8659_0_0t6
private theorem n8659_0_0j7 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t7
private theorem n8659_0_0j8 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t8
private theorem n8659_0_0j9 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8659_0_0v (by simp) n8659_0_0t9
private theorem n8659_0_0j4 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8659_valid endpointValue8660_valid endpointPass8659_4
private theorem n8659_0_0j10 : SpanFeatureComponent (atomOwner ⟨8659,by decide⟩) 134 (⟨140613559,209715200,by decide,by decide⟩ : ℚ) (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8659_valid endpointValue8660_valid endpointPass8659_10
theorem atomReplay8659 : Numerics.SpanFeatureBounds (atomOwner ⟨8659,by decide⟩) (atomSpan ⟨8659,by decide⟩) (atomLeft ⟨8659,by decide⟩) (atomRight ⟨8659,by decide⟩) := by
  have hs : atomSpan ⟨8659,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8659,by decide⟩ = (⟨140613559,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8659,by decide⟩ = (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8659_0_0j0
  · exact n8659_0_0j1
  · exact n8659_0_0j2
  · exact n8659_0_0j3
  · exact n8659_0_0j4
  · exact n8659_0_0j5
  · exact n8659_0_0j6
  · exact n8659_0_0j7
  · exact n8659_0_0j8
  · exact n8659_0_0j9
  · exact n8659_0_0j10
private theorem n8660_0_0j0 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t0
private theorem n8660_0_0j1 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t1
private theorem n8660_0_0j2 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t2
private theorem n8660_0_0j3 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t3
private theorem n8660_0_0j5 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t5
private theorem n8660_0_0j6 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8660_0_0v (fun _ => activeSpan134) n8660_0_0t6
private theorem n8660_0_0j7 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t7
private theorem n8660_0_0j8 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t8
private theorem n8660_0_0j9 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8660_0_0v (by simp) n8660_0_0t9
private theorem n8660_0_0j4 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8660_valid endpointValue8661_valid endpointPass8660_4
private theorem n8660_0_0j10 : SpanFeatureComponent (atomOwner ⟨8660,by decide⟩) 134 (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) (⟨59322437,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8660_valid endpointValue8661_valid endpointPass8660_10
theorem atomReplay8660 : Numerics.SpanFeatureBounds (atomOwner ⟨8660,by decide⟩) (atomSpan ⟨8660,by decide⟩) (atomLeft ⟨8660,by decide⟩) (atomRight ⟨8660,by decide⟩) := by
  have hs : atomSpan ⟨8660,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8660,by decide⟩ = (⟨6074561509,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8660,by decide⟩ = (⟨59322437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8660_0_0j0
  · exact n8660_0_0j1
  · exact n8660_0_0j2
  · exact n8660_0_0j3
  · exact n8660_0_0j4
  · exact n8660_0_0j5
  · exact n8660_0_0j6
  · exact n8660_0_0j7
  · exact n8660_0_0j8
  · exact n8660_0_0j9
  · exact n8660_0_0j10
private theorem n8661_0_0j0 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t0
private theorem n8661_0_0j1 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t1
private theorem n8661_0_0j2 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t2
private theorem n8661_0_0j3 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t3
private theorem n8661_0_0j5 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t5
private theorem n8661_0_0j6 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8661_0_0v (fun _ => activeSpan134) n8661_0_0t6
private theorem n8661_0_0j7 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t7
private theorem n8661_0_0j8 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t8
private theorem n8661_0_0j9 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8661_0_0v (by simp) n8661_0_0t9
private theorem n8661_0_0j4 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8661_valid endpointValue8662_valid endpointPass8661_4
private theorem n8661_0_0j10 : SpanFeatureComponent (atomOwner ⟨8661,by decide⟩) 134 (⟨59322437,88473600,by decide,by decide⟩ : ℚ) (⟨224987921,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8661_valid endpointValue8662_valid endpointPass8661_10
theorem atomReplay8661 : Numerics.SpanFeatureBounds (atomOwner ⟨8661,by decide⟩) (atomSpan ⟨8661,by decide⟩) (atomLeft ⟨8661,by decide⟩) (atomRight ⟨8661,by decide⟩) := by
  have hs : atomSpan ⟨8661,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8661,by decide⟩ = (⟨59322437,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8661,by decide⟩ = (⟨224987921,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8661_0_0j0
  · exact n8661_0_0j1
  · exact n8661_0_0j2
  · exact n8661_0_0j3
  · exact n8661_0_0j4
  · exact n8661_0_0j5
  · exact n8661_0_0j6
  · exact n8661_0_0j7
  · exact n8661_0_0j8
  · exact n8661_0_0j9
  · exact n8661_0_0j10
private theorem n8662_0_0j0 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t0
private theorem n8662_0_0j1 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t1
private theorem n8662_0_0j2 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t2
private theorem n8662_0_0j3 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t3
private theorem n8662_0_0j5 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t5
private theorem n8662_0_0j6 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8662_0_0v (fun _ => activeSpan134) n8662_0_0t6
private theorem n8662_0_0j7 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t7
private theorem n8662_0_0j8 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t8
private theorem n8662_0_0j9 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8662_0_0v (by simp) n8662_0_0t9
private theorem n8662_0_0j4 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8662_valid endpointValue8663_valid endpointPass8662_4
private theorem n8662_0_0j10 : SpanFeatureComponent (atomOwner ⟨8662,by decide⟩) 134 (⟨224987921,335544320,by decide,by decide⟩ : ℚ) (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8662_valid endpointValue8663_valid endpointPass8662_10
theorem atomReplay8662 : Numerics.SpanFeatureBounds (atomOwner ⟨8662,by decide⟩) (atomSpan ⟨8662,by decide⟩) (atomLeft ⟨8662,by decide⟩) (atomRight ⟨8662,by decide⟩) := by
  have hs : atomSpan ⟨8662,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8662,by decide⟩ = (⟨224987921,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8662,by decide⟩ = (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8662_0_0j0
  · exact n8662_0_0j1
  · exact n8662_0_0j2
  · exact n8662_0_0j3
  · exact n8662_0_0j4
  · exact n8662_0_0j5
  · exact n8662_0_0j6
  · exact n8662_0_0j7
  · exact n8662_0_0j8
  · exact n8662_0_0j9
  · exact n8662_0_0j10
private theorem n8663_0_0j0 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t0
private theorem n8663_0_0j1 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t1
private theorem n8663_0_0j2 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t2
private theorem n8663_0_0j3 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t3
private theorem n8663_0_0j5 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t5
private theorem n8663_0_0j6 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8663_0_0v (fun _ => activeSpan134) n8663_0_0t6
private theorem n8663_0_0j7 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t7
private theorem n8663_0_0j8 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t8
private theorem n8663_0_0j9 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8663_0_0v (by simp) n8663_0_0t9
private theorem n8663_0_0j4 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8663_valid endpointValue8664_valid endpointPass8663_4
private theorem n8663_0_0j10 : SpanFeatureComponent (atomOwner ⟨8663,by decide⟩) 134 (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8663_valid endpointValue8664_valid endpointPass8663_10
theorem atomReplay8663 : Numerics.SpanFeatureBounds (atomOwner ⟨8663,by decide⟩) (atomSpan ⟨8663,by decide⟩) (atomLeft ⟨8663,by decide⟩) (atomRight ⟨8663,by decide⟩) := by
  have hs : atomSpan ⟨8663,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8663,by decide⟩ = (⟨3796706539,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8663,by decide⟩ = (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8663_0_0j0
  · exact n8663_0_0j1
  · exact n8663_0_0j2
  · exact n8663_0_0j3
  · exact n8663_0_0j4
  · exact n8663_0_0j5
  · exact n8663_0_0j6
  · exact n8663_0_0j7
  · exact n8663_0_0j8
  · exact n8663_0_0j9
  · exact n8663_0_0j10
private theorem n8664_0_0j0 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t0
private theorem n8664_0_0j1 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t1
private theorem n8664_0_0j2 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t2
private theorem n8664_0_0j3 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t3
private theorem n8664_0_0j5 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t5
private theorem n8664_0_0j6 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8664_0_0v (fun _ => activeSpan134) n8664_0_0t6
private theorem n8664_0_0j7 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t7
private theorem n8664_0_0j8 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t8
private theorem n8664_0_0j9 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8664_0_0v (by simp) n8664_0_0t9
private theorem n8664_0_0j4 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8664_valid endpointValue8665_valid endpointPass8664_4
private theorem n8664_0_0j10 : SpanFeatureComponent (atomOwner ⟨8664,by decide⟩) 134 (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) (⟨703107,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8664_valid endpointValue8665_valid endpointPass8664_10
theorem atomReplay8664 : Numerics.SpanFeatureBounds (atomOwner ⟨8664,by decide⟩) (atomSpan ⟨8664,by decide⟩) (atomLeft ⟨8664,by decide⟩) (atomRight ⟨8664,by decide⟩) := by
  have hs : atomSpan ⟨8664,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8664,by decide⟩ = (⟨30373936669,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8664,by decide⟩ = (⟨703107,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8664_0_0j0
  · exact n8664_0_0j1
  · exact n8664_0_0j2
  · exact n8664_0_0j3
  · exact n8664_0_0j4
  · exact n8664_0_0j5
  · exact n8664_0_0j6
  · exact n8664_0_0j7
  · exact n8664_0_0j8
  · exact n8664_0_0j9
  · exact n8664_0_0j10
private theorem n8665_0_0j0 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t0
private theorem n8665_0_0j1 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t1
private theorem n8665_0_0j2 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t2
private theorem n8665_0_0j3 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t3
private theorem n8665_0_0j5 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t5
private theorem n8665_0_0j6 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8665_0_0v (fun _ => activeSpan134) n8665_0_0t6
private theorem n8665_0_0j7 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t7
private theorem n8665_0_0j8 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t8
private theorem n8665_0_0j9 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8665_0_0v (by simp) n8665_0_0t9
private theorem n8665_0_0j4 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8665_valid endpointValue8666_valid endpointPass8665_4
private theorem n8665_0_0j10 : SpanFeatureComponent (atomOwner ⟨8665,by decide⟩) 134 (⟨703107,1048576,by decide,by decide⟩ : ℚ) (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8665_valid endpointValue8666_valid endpointPass8665_10
theorem atomReplay8665 : Numerics.SpanFeatureBounds (atomOwner ⟨8665,by decide⟩) (atomSpan ⟨8665,by decide⟩) (atomLeft ⟨8665,by decide⟩) (atomRight ⟨8665,by decide⟩) := by
  have hs : atomSpan ⟨8665,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8665,by decide⟩ = (⟨703107,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8665,by decide⟩ = (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8665_0_0j0
  · exact n8665_0_0j1
  · exact n8665_0_0j2
  · exact n8665_0_0j3
  · exact n8665_0_0j4
  · exact n8665_0_0j5
  · exact n8665_0_0j6
  · exact n8665_0_0j7
  · exact n8665_0_0j8
  · exact n8665_0_0j9
  · exact n8665_0_0j10
private theorem n8666_0_0j0 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t0
private theorem n8666_0_0j1 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t1
private theorem n8666_0_0j2 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t2
private theorem n8666_0_0j3 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t3
private theorem n8666_0_0j5 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t5
private theorem n8666_0_0j6 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8666_0_0v (fun _ => activeSpan134) n8666_0_0t6
private theorem n8666_0_0j7 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t7
private theorem n8666_0_0j8 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t8
private theorem n8666_0_0j9 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8666_0_0v (by simp) n8666_0_0t9
private theorem n8666_0_0j4 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8666_valid endpointValue8667_valid endpointPass8666_4
private theorem n8666_0_0j10 : SpanFeatureComponent (atomOwner ⟨8666,by decide⟩) 134 (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8666_valid endpointValue8667_valid endpointPass8666_10
theorem atomReplay8666 : Numerics.SpanFeatureBounds (atomOwner ⟨8666,by decide⟩) (atomSpan ⟨8666,by decide⟩) (atomLeft ⟨8666,by decide⟩) (atomRight ⟨8666,by decide⟩) := by
  have hs : atomSpan ⟨8666,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8666,by decide⟩ = (⟨30374509499,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8666,by decide⟩ = (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8666_0_0j0
  · exact n8666_0_0j1
  · exact n8666_0_0j2
  · exact n8666_0_0j3
  · exact n8666_0_0j4
  · exact n8666_0_0j5
  · exact n8666_0_0j6
  · exact n8666_0_0j7
  · exact n8666_0_0j8
  · exact n8666_0_0j9
  · exact n8666_0_0j10
private theorem n8667_0_0j0 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t0
private theorem n8667_0_0j1 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t1
private theorem n8667_0_0j2 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t2
private theorem n8667_0_0j3 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t3
private theorem n8667_0_0j5 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t5
private theorem n8667_0_0j6 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8667_0_0v (fun _ => activeSpan134) n8667_0_0t6
private theorem n8667_0_0j7 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t7
private theorem n8667_0_0j8 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t8
private theorem n8667_0_0j9 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8667_0_0v (by simp) n8667_0_0t9
private theorem n8667_0_0j4 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8667_valid endpointValue8668_valid endpointPass8667_4
private theorem n8667_0_0j10 : SpanFeatureComponent (atomOwner ⟨8667,by decide⟩) 134 (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8667_valid endpointValue8668_valid endpointPass8667_10
theorem atomReplay8667 : Numerics.SpanFeatureBounds (atomOwner ⟨8667,by decide⟩) (atomSpan ⟨8667,by decide⟩) (atomLeft ⟨8667,by decide⟩) (atomRight ⟨8667,by decide⟩) := by
  have hs : atomSpan ⟨8667,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8667,by decide⟩ = (⟨759369949,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8667,by decide⟩ = (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8667_0_0j0
  · exact n8667_0_0j1
  · exact n8667_0_0j2
  · exact n8667_0_0j3
  · exact n8667_0_0j4
  · exact n8667_0_0j5
  · exact n8667_0_0j6
  · exact n8667_0_0j7
  · exact n8667_0_0j8
  · exact n8667_0_0j9
  · exact n8667_0_0j10
private theorem n8668_0_0j0 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t0
private theorem n8668_0_0j1 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t1
private theorem n8668_0_0j2 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t2
private theorem n8668_0_0j3 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t3
private theorem n8668_0_0j5 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t5
private theorem n8668_0_0j6 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8668_0_0v (fun _ => activeSpan134) n8668_0_0t6
private theorem n8668_0_0j7 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t7
private theorem n8668_0_0j8 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t8
private theorem n8668_0_0j9 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8668_0_0v (by simp) n8668_0_0t9
private theorem n8668_0_0j4 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8668_valid endpointValue8669_valid endpointPass8668_4
private theorem n8668_0_0j10 : SpanFeatureComponent (atomOwner ⟨8668,by decide⟩) 134 (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) (⟨926983,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8668_valid endpointValue8669_valid endpointPass8668_10
theorem atomReplay8668 : Numerics.SpanFeatureBounds (atomOwner ⟨8668,by decide⟩) (atomSpan ⟨8668,by decide⟩) (atomLeft ⟨8668,by decide⟩) (atomRight ⟨8668,by decide⟩) := by
  have hs : atomSpan ⟨8668,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8668,by decide⟩ = (⟨1125003251,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8668,by decide⟩ = (⟨926983,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8668_0_0j0
  · exact n8668_0_0j1
  · exact n8668_0_0j2
  · exact n8668_0_0j3
  · exact n8668_0_0j4
  · exact n8668_0_0j5
  · exact n8668_0_0j6
  · exact n8668_0_0j7
  · exact n8668_0_0j8
  · exact n8668_0_0j9
  · exact n8668_0_0j10
private theorem n8669_0_0j0 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t0
private theorem n8669_0_0j1 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t1
private theorem n8669_0_0j2 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t2
private theorem n8669_0_0j3 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t3
private theorem n8669_0_0j5 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t5
private theorem n8669_0_0j6 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8669_0_0v (fun _ => activeSpan134) n8669_0_0t6
private theorem n8669_0_0j7 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t7
private theorem n8669_0_0j8 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t8
private theorem n8669_0_0j9 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8669_0_0v (by simp) n8669_0_0t9
private theorem n8669_0_0j4 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8669_valid endpointValue8670_valid endpointPass8669_4
private theorem n8669_0_0j10 : SpanFeatureComponent (atomOwner ⟨8669,by decide⟩) 134 (⟨926983,1382400,by decide,by decide⟩ : ℚ) (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8669_valid endpointValue8670_valid endpointPass8669_10
theorem atomReplay8669 : Numerics.SpanFeatureBounds (atomOwner ⟨8669,by decide⟩) (atomSpan ⟨8669,by decide⟩) (atomLeft ⟨8669,by decide⟩) (atomRight ⟨8669,by decide⟩) := by
  have hs : atomSpan ⟨8669,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8669,by decide⟩ = (⟨926983,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8669,by decide⟩ = (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8669_0_0j0
  · exact n8669_0_0j1
  · exact n8669_0_0j2
  · exact n8669_0_0j3
  · exact n8669_0_0j4
  · exact n8669_0_0j5
  · exact n8669_0_0j6
  · exact n8669_0_0j7
  · exact n8669_0_0j8
  · exact n8669_0_0j9
  · exact n8669_0_0j10
private theorem n8670_0_0j0 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t0
private theorem n8670_0_0j1 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t1
private theorem n8670_0_0j2 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t2
private theorem n8670_0_0j3 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t3
private theorem n8670_0_0j5 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t5
private theorem n8670_0_0j6 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8670_0_0v (fun _ => activeSpan134) n8670_0_0t6
private theorem n8670_0_0j7 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t7
private theorem n8670_0_0j8 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t8
private theorem n8670_0_0j9 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8670_0_0v (by simp) n8670_0_0t9
private theorem n8670_0_0j4 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8670_valid endpointValue8671_valid endpointPass8670_4
private theorem n8670_0_0j10 : SpanFeatureComponent (atomOwner ⟨8670,by decide⟩) 134 (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) (⟨140629469,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8670_valid endpointValue8671_valid endpointPass8670_10
theorem atomReplay8670 : Numerics.SpanFeatureBounds (atomOwner ⟨8670,by decide⟩) (atomSpan ⟨8670,by decide⟩) (atomLeft ⟨8670,by decide⟩) (atomRight ⟨8670,by decide⟩) := by
  have hs : atomSpan ⟨8670,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8670,by decide⟩ = (⟨6075134291,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8670,by decide⟩ = (⟨140629469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8670_0_0j0
  · exact n8670_0_0j1
  · exact n8670_0_0j2
  · exact n8670_0_0j3
  · exact n8670_0_0j4
  · exact n8670_0_0j5
  · exact n8670_0_0j6
  · exact n8670_0_0j7
  · exact n8670_0_0j8
  · exact n8670_0_0j9
  · exact n8670_0_0j10
private theorem n8671_0_0j0 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t0
private theorem n8671_0_0j1 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t1
private theorem n8671_0_0j2 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t2
private theorem n8671_0_0j3 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t3
private theorem n8671_0_0j5 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t5
private theorem n8671_0_0j6 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8671_0_0v (fun _ => activeSpan134) n8671_0_0t6
private theorem n8671_0_0j7 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t7
private theorem n8671_0_0j8 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t8
private theorem n8671_0_0j9 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8671_0_0v (by simp) n8671_0_0t9
private theorem n8671_0_0j4 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8671_valid endpointValue8672_valid endpointPass8671_4
private theorem n8671_0_0j10 : SpanFeatureComponent (atomOwner ⟨8671,by decide⟩) 134 (⟨140629469,209715200,by decide,by decide⟩ : ℚ) (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8671_valid endpointValue8672_valid endpointPass8671_10
theorem atomReplay8671 : Numerics.SpanFeatureBounds (atomOwner ⟨8671,by decide⟩) (atomSpan ⟨8671,by decide⟩) (atomLeft ⟨8671,by decide⟩) (atomRight ⟨8671,by decide⟩) := by
  have hs : atomSpan ⟨8671,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8671,by decide⟩ = (⟨140629469,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8671,by decide⟩ = (⟨6075252097,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8671_0_0j0
  · exact n8671_0_0j1
  · exact n8671_0_0j2
  · exact n8671_0_0j3
  · exact n8671_0_0j4
  · exact n8671_0_0j5
  · exact n8671_0_0j6
  · exact n8671_0_0j7
  · exact n8671_0_0j8
  · exact n8671_0_0j9
  · exact n8671_0_0j10

theorem replayPart270 : CoversIndices AtomReplayed 8640 8672 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8640 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8640
  · intro h
    exact atomReplay8641
  · intro h
    exact atomReplay8642
  · intro h
    exact atomReplay8643
  · intro h
    exact atomReplay8644
  · intro h
    exact atomReplay8645
  · intro h
    exact atomReplay8646
  · intro h
    exact atomReplay8647
  · intro h
    exact atomReplay8648
  · intro h
    exact atomReplay8649
  · intro h
    exact atomReplay8650
  · intro h
    exact atomReplay8651
  · intro h
    exact atomReplay8652
  · intro h
    exact atomReplay8653
  · intro h
    exact atomReplay8654
  · intro h
    exact atomReplay8655
  · intro h
    exact atomReplay8656
  · intro h
    exact atomReplay8657
  · intro h
    exact atomReplay8658
  · intro h
    exact atomReplay8659
  · intro h
    exact atomReplay8660
  · intro h
    exact atomReplay8661
  · intro h
    exact atomReplay8662
  · intro h
    exact atomReplay8663
  · intro h
    exact atomReplay8664
  · intro h
    exact atomReplay8665
  · intro h
    exact atomReplay8666
  · intro h
    exact atomReplay8667
  · intro h
    exact atomReplay8668
  · intro h
    exact atomReplay8669
  · intro h
    exact atomReplay8670
  · intro h
    exact atomReplay8671
end Frankl.CertificateFeature
