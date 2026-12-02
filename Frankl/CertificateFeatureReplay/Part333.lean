import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part333
import Frankl.CertificateFeatureReplay.Part331
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10656_0_0j0 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t0
private theorem n10656_0_0j1 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t1
private theorem n10656_0_0j2 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t2
private theorem n10656_0_0j3 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t3
private theorem n10656_0_0j5 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t5
private theorem n10656_0_0j6 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10656_0_0v (fun _ => activeSpan137) n10656_0_0t6
private theorem n10656_0_0j7 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t7
private theorem n10656_0_0j8 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t8
private theorem n10656_0_0j9 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10656_0_0v (by simp) n10656_0_0t9
private theorem n10656_0_0j4 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10656_valid endpointValue10657_valid endpointPass10656_4
private theorem n10656_0_0j10 : SpanFeatureComponent (atomOwner ⟨10656,by decide⟩) 137 (⟨18025471,26214400,by decide,by decide⟩ : ℚ) (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10656_valid endpointValue10657_valid endpointPass10656_10
theorem atomReplay10656 : Numerics.SpanFeatureBounds (atomOwner ⟨10656,by decide⟩) (atomSpan ⟨10656,by decide⟩) (atomLeft ⟨10656,by decide⟩) (atomRight ⟨10656,by decide⟩) := by
  have hs : atomSpan ⟨10656,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10656,by decide⟩ = (⟨18025471,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10656,by decide⟩ = (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10656_0_0j0
  · exact n10656_0_0j1
  · exact n10656_0_0j2
  · exact n10656_0_0j3
  · exact n10656_0_0j4
  · exact n10656_0_0j5
  · exact n10656_0_0j6
  · exact n10656_0_0j7
  · exact n10656_0_0j8
  · exact n10656_0_0j9
  · exact n10656_0_0j10
private theorem n10657_0_0j0 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t0
private theorem n10657_0_0j1 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t1
private theorem n10657_0_0j2 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t2
private theorem n10657_0_0j3 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t3
private theorem n10657_0_0j5 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t5
private theorem n10657_0_0j6 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10657_0_0v (fun _ => activeSpan137) n10657_0_0t6
private theorem n10657_0_0j7 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t7
private theorem n10657_0_0j8 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t8
private theorem n10657_0_0j9 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10657_0_0v (by simp) n10657_0_0t9
private theorem n10657_0_0j4 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10657_valid endpointValue10658_valid endpointPass10657_4
private theorem n10657_0_0j10 : SpanFeatureComponent (atomOwner ⟨10657,by decide⟩) 137 (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10657_valid endpointValue10658_valid endpointPass10657_10
theorem atomReplay10657 : Numerics.SpanFeatureBounds (atomOwner ⟨10657,by decide⟩) (atomSpan ⟨10657,by decide⟩) (atomLeft ⟨10657,by decide⟩) (atomRight ⟨10657,by decide⟩) := by
  have hs : atomSpan ⟨10657,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10657,by decide⟩ = (⟨31148455787,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10657,by decide⟩ = (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10657_0_0j0
  · exact n10657_0_0j1
  · exact n10657_0_0j2
  · exact n10657_0_0j3
  · exact n10657_0_0j4
  · exact n10657_0_0j5
  · exact n10657_0_0j6
  · exact n10657_0_0j7
  · exact n10657_0_0j8
  · exact n10657_0_0j9
  · exact n10657_0_0j10
private theorem n10658_0_0j0 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t0
private theorem n10658_0_0j1 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t1
private theorem n10658_0_0j2 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t2
private theorem n10658_0_0j3 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t3
private theorem n10658_0_0j5 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t5
private theorem n10658_0_0j6 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10658_0_0v (fun _ => activeSpan137) n10658_0_0t6
private theorem n10658_0_0j7 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t7
private theorem n10658_0_0j8 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t8
private theorem n10658_0_0j9 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10658_0_0v (by simp) n10658_0_0t9
private theorem n10658_0_0j4 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10658_valid endpointValue10659_valid endpointPass10658_4
private theorem n10658_0_0j10 : SpanFeatureComponent (atomOwner ⟨10658,by decide⟩) 137 (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) (⟨230735847,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10658_valid endpointValue10659_valid endpointPass10658_10
theorem atomReplay10658 : Numerics.SpanFeatureBounds (atomOwner ⟨10658,by decide⟩) (atomSpan ⟨10658,by decide⟩) (atomLeft ⟨10658,by decide⟩) (atomRight ⟨10658,by decide⟩) := by
  have hs : atomSpan ⟨10658,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10658,by decide⟩ = (⟨3893612201,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10658,by decide⟩ = (⟨230735847,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10658_0_0j0
  · exact n10658_0_0j1
  · exact n10658_0_0j2
  · exact n10658_0_0j3
  · exact n10658_0_0j4
  · exact n10658_0_0j5
  · exact n10658_0_0j6
  · exact n10658_0_0j7
  · exact n10658_0_0j8
  · exact n10658_0_0j9
  · exact n10658_0_0j10
private theorem n10659_0_0j0 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t0
private theorem n10659_0_0j1 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t1
private theorem n10659_0_0j2 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t2
private theorem n10659_0_0j3 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t3
private theorem n10659_0_0j5 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t5
private theorem n10659_0_0j6 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10659_0_0v (fun _ => activeSpan137) n10659_0_0t6
private theorem n10659_0_0j7 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t7
private theorem n10659_0_0j8 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t8
private theorem n10659_0_0j9 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10659_0_0v (by simp) n10659_0_0t9
private theorem n10659_0_0j4 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10659_valid endpointValue10660_valid endpointPass10659_4
private theorem n10659_0_0j10 : SpanFeatureComponent (atomOwner ⟨10659,by decide⟩) 137 (⟨230735847,335544320,by decide,by decide⟩ : ℚ) (⟨7604927,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10659_valid endpointValue10660_valid endpointPass10659_10
theorem atomReplay10659 : Numerics.SpanFeatureBounds (atomOwner ⟨10659,by decide⟩) (atomSpan ⟨10659,by decide⟩) (atomLeft ⟨10659,by decide⟩) (atomRight ⟨10659,by decide⟩) := by
  have hs : atomSpan ⟨10659,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10659,by decide⟩ = (⟨230735847,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10659,by decide⟩ = (⟨7604927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10659_0_0j0
  · exact n10659_0_0j1
  · exact n10659_0_0j2
  · exact n10659_0_0j3
  · exact n10659_0_0j4
  · exact n10659_0_0j5
  · exact n10659_0_0j6
  · exact n10659_0_0j7
  · exact n10659_0_0j8
  · exact n10659_0_0j9
  · exact n10659_0_0j10
private theorem n10660_0_0j0 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t0
private theorem n10660_0_0j1 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t1
private theorem n10660_0_0j2 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t2
private theorem n10660_0_0j3 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t3
private theorem n10660_0_0j5 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t5
private theorem n10660_0_0j6 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10660_0_0v (fun _ => activeSpan137) n10660_0_0t6
private theorem n10660_0_0j7 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t7
private theorem n10660_0_0j8 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t8
private theorem n10660_0_0j9 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10660_0_0v (by simp) n10660_0_0t9
private theorem n10660_0_0j4 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10660_valid endpointValue10661_valid endpointPass10660_4
private theorem n10660_0_0j10 : SpanFeatureComponent (atomOwner ⟨10660,by decide⟩) 137 (⟨7604927,11059200,by decide,by decide⟩ : ℚ) (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10660_valid endpointValue10661_valid endpointPass10660_10
theorem atomReplay10660 : Numerics.SpanFeatureBounds (atomOwner ⟨10660,by decide⟩) (atomSpan ⟨10660,by decide⟩) (atomLeft ⟨10660,by decide⟩) (atomRight ⟨10660,by decide⟩) := by
  have hs : atomSpan ⟨10660,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10660,by decide⟩ = (⟨7604927,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10660,by decide⟩ = (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10660_0_0j0
  · exact n10660_0_0j1
  · exact n10660_0_0j2
  · exact n10660_0_0j3
  · exact n10660_0_0j4
  · exact n10660_0_0j5
  · exact n10660_0_0j6
  · exact n10660_0_0j7
  · exact n10660_0_0j8
  · exact n10660_0_0j9
  · exact n10660_0_0j10
private theorem n10661_0_0j0 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t0
private theorem n10661_0_0j1 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t1
private theorem n10661_0_0j2 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t2
private theorem n10661_0_0j3 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t3
private theorem n10661_0_0j5 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t5
private theorem n10661_0_0j6 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10661_0_0v (fun _ => activeSpan137) n10661_0_0t6
private theorem n10661_0_0j7 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t7
private theorem n10661_0_0j8 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t8
private theorem n10661_0_0j9 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10661_0_0v (by simp) n10661_0_0t9
private theorem n10661_0_0j4 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10661_valid endpointValue10662_valid endpointPass10661_4
private theorem n10661_0_0j10 : SpanFeatureComponent (atomOwner ⟨10661,by decide⟩) 137 (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) (⟨144216037,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10661_valid endpointValue10662_valid endpointPass10661_10
theorem atomReplay10661 : Numerics.SpanFeatureBounds (atomOwner ⟨10661,by decide⟩) (atomSpan ⟨10661,by decide⟩) (atomLeft ⟨10661,by decide⟩) (atomRight ⟨10661,by decide⟩) := by
  have hs : atomSpan ⟨10661,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10661,by decide⟩ = (⟨31150222543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10661,by decide⟩ = (⟨144216037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10661_0_0j0
  · exact n10661_0_0j1
  · exact n10661_0_0j2
  · exact n10661_0_0j3
  · exact n10661_0_0j4
  · exact n10661_0_0j5
  · exact n10661_0_0j6
  · exact n10661_0_0j7
  · exact n10661_0_0j8
  · exact n10661_0_0j9
  · exact n10661_0_0j10
private theorem n10662_0_0j0 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t0
private theorem n10662_0_0j1 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t1
private theorem n10662_0_0j2 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t2
private theorem n10662_0_0j3 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t3
private theorem n10662_0_0j5 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t5
private theorem n10662_0_0j6 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10662_0_0v (fun _ => activeSpan137) n10662_0_0t6
private theorem n10662_0_0j7 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t7
private theorem n10662_0_0j8 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t8
private theorem n10662_0_0j9 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10662_0_0v (by simp) n10662_0_0t9
private theorem n10662_0_0j4 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10662_valid endpointValue10663_valid endpointPass10662_4
private theorem n10662_0_0j10 : SpanFeatureComponent (atomOwner ⟨10662,by decide⟩) 137 (⟨144216037,209715200,by decide,by decide⟩ : ℚ) (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10662_valid endpointValue10663_valid endpointPass10662_10
theorem atomReplay10662 : Numerics.SpanFeatureBounds (atomOwner ⟨10662,by decide⟩) (atomSpan ⟨10662,by decide⟩) (atomLeft ⟨10662,by decide⟩) (atomRight ⟨10662,by decide⟩) := by
  have hs : atomSpan ⟨10662,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10662,by decide⟩ = (⟨144216037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10662,by decide⟩ = (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10662_0_0j0
  · exact n10662_0_0j1
  · exact n10662_0_0j2
  · exact n10662_0_0j3
  · exact n10662_0_0j4
  · exact n10662_0_0j5
  · exact n10662_0_0j6
  · exact n10662_0_0j7
  · exact n10662_0_0j8
  · exact n10662_0_0j9
  · exact n10662_0_0j10
private theorem n10663_0_0j0 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t0
private theorem n10663_0_0j1 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t1
private theorem n10663_0_0j2 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t2
private theorem n10663_0_0j3 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t3
private theorem n10663_0_0j5 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t5
private theorem n10663_0_0j6 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10663_0_0v (fun _ => activeSpan137) n10663_0_0t6
private theorem n10663_0_0j7 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t7
private theorem n10663_0_0j8 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t8
private theorem n10663_0_0j9 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10663_0_0v (by simp) n10663_0_0t9
private theorem n10663_0_0j4 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10663_valid endpointValue10664_valid endpointPass10663_4
private theorem n10663_0_0j10 : SpanFeatureComponent (atomOwner ⟨10663,by decide⟩) 137 (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) (⟨97348583,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10663_valid endpointValue10664_valid endpointPass10663_10
theorem atomReplay10663 : Numerics.SpanFeatureBounds (atomOwner ⟨10663,by decide⟩) (atomSpan ⟨10663,by decide⟩) (atomLeft ⟨10663,by decide⟩) (atomRight ⟨10663,by decide⟩) := by
  have hs : atomSpan ⟨10663,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10663,by decide⟩ = (⟨31151105333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10663,by decide⟩ = (⟨97348583,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10663_0_0j0
  · exact n10663_0_0j1
  · exact n10663_0_0j2
  · exact n10663_0_0j3
  · exact n10663_0_0j4
  · exact n10663_0_0j5
  · exact n10663_0_0j6
  · exact n10663_0_0j7
  · exact n10663_0_0j8
  · exact n10663_0_0j9
  · exact n10663_0_0j10
private theorem n10664_0_0j0 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t0
private theorem n10664_0_0j1 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t1
private theorem n10664_0_0j2 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t2
private theorem n10664_0_0j3 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t3
private theorem n10664_0_0j5 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t5
private theorem n10664_0_0j6 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10664_0_0v (fun _ => activeSpan137) n10664_0_0t6
private theorem n10664_0_0j7 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t7
private theorem n10664_0_0j8 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t8
private theorem n10664_0_0j9 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10664_0_0v (by simp) n10664_0_0t9
private theorem n10664_0_0j4 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10664_valid endpointValue10665_valid endpointPass10664_4
private theorem n10664_0_0j10 : SpanFeatureComponent (atomOwner ⟨10664,by decide⟩) 137 (⟨97348583,141557760,by decide,by decide⟩ : ℚ) (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10664_valid endpointValue10665_valid endpointPass10664_10
theorem atomReplay10664 : Numerics.SpanFeatureBounds (atomOwner ⟨10664,by decide⟩) (atomSpan ⟨10664,by decide⟩) (atomLeft ⟨10664,by decide⟩) (atomRight ⟨10664,by decide⟩) := by
  have hs : atomSpan ⟨10664,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10664,by decide⟩ = (⟨97348583,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10664,by decide⟩ = (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10664_0_0j0
  · exact n10664_0_0j1
  · exact n10664_0_0j2
  · exact n10664_0_0j3
  · exact n10664_0_0j4
  · exact n10664_0_0j5
  · exact n10664_0_0j6
  · exact n10664_0_0j7
  · exact n10664_0_0j8
  · exact n10664_0_0j9
  · exact n10664_0_0j10
private theorem n10665_0_0j0 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t0
private theorem n10665_0_0j1 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t1
private theorem n10665_0_0j2 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t2
private theorem n10665_0_0j3 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t3
private theorem n10665_0_0j5 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t5
private theorem n10665_0_0j6 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10665_0_0v (fun _ => activeSpan137) n10665_0_0t6
private theorem n10665_0_0j7 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t7
private theorem n10665_0_0j8 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t8
private theorem n10665_0_0j9 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10665_0_0v (by simp) n10665_0_0t9
private theorem n10665_0_0j4 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10665_valid endpointValue10666_valid endpointPass10665_4
private theorem n10665_0_0j10 : SpanFeatureComponent (atomOwner ⟨10665,by decide⟩) 137 (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10665_valid endpointValue10666_valid endpointPass10665_10
theorem atomReplay10665 : Numerics.SpanFeatureBounds (atomOwner ⟨10665,by decide⟩) (atomSpan ⟨10665,by decide⟩) (atomLeft ⟨10665,by decide⟩) (atomRight ⟨10665,by decide⟩) := by
  have hs : atomSpan ⟨10665,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10665,by decide⟩ = (⟨1153777321,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10665,by decide⟩ = (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10665_0_0j0
  · exact n10665_0_0j1
  · exact n10665_0_0j2
  · exact n10665_0_0j3
  · exact n10665_0_0j4
  · exact n10665_0_0j5
  · exact n10665_0_0j6
  · exact n10665_0_0j7
  · exact n10665_0_0j8
  · exact n10665_0_0j9
  · exact n10665_0_0j10
private theorem n10666_0_0j0 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t0
private theorem n10666_0_0j1 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t1
private theorem n10666_0_0j2 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t2
private theorem n10666_0_0j3 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t3
private theorem n10666_0_0j5 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t5
private theorem n10666_0_0j6 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10666_0_0v (fun _ => activeSpan137) n10666_0_0t6
private theorem n10666_0_0j7 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t7
private theorem n10666_0_0j8 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t8
private theorem n10666_0_0j9 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10666_0_0v (by simp) n10666_0_0t9
private theorem n10666_0_0j4 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10666_valid endpointValue10667_valid endpointPass10666_4
private theorem n10666_0_0j10 : SpanFeatureComponent (atomOwner ⟨10666,by decide⟩) 137 (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10666_valid endpointValue10667_valid endpointPass10666_10
theorem atomReplay10666 : Numerics.SpanFeatureBounds (atomOwner ⟨10666,by decide⟩) (atomSpan ⟨10666,by decide⟩) (atomLeft ⟨10666,by decide⟩) (atomRight ⟨10666,by decide⟩) := by
  have hs : atomSpan ⟨10666,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10666,by decide⟩ = (⟨3894053581,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10666,by decide⟩ = (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10666_0_0j0
  · exact n10666_0_0j1
  · exact n10666_0_0j2
  · exact n10666_0_0j3
  · exact n10666_0_0j4
  · exact n10666_0_0j5
  · exact n10666_0_0j6
  · exact n10666_0_0j7
  · exact n10666_0_0j8
  · exact n10666_0_0j9
  · exact n10666_0_0j10
private theorem n10667_0_0j0 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t0
private theorem n10667_0_0j1 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t1
private theorem n10667_0_0j2 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t2
private theorem n10667_0_0j3 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t3
private theorem n10667_0_0j5 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t5
private theorem n10667_0_0j6 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10667_0_0v (fun _ => activeSpan137) n10667_0_0t6
private theorem n10667_0_0j7 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t7
private theorem n10667_0_0j8 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t8
private theorem n10667_0_0j9 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10667_0_0v (by simp) n10667_0_0t9
private theorem n10667_0_0j4 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10667_valid endpointValue10668_valid endpointPass10667_4
private theorem n10667_0_0j10 : SpanFeatureComponent (atomOwner ⟨10667,by decide⟩) 137 (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) (⟨2253567,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10667_valid endpointValue10668_valid endpointPass10667_10
theorem atomReplay10667 : Numerics.SpanFeatureBounds (atomOwner ⟨10667,by decide⟩) (atomSpan ⟨10667,by decide⟩) (atomLeft ⟨10667,by decide⟩) (atomRight ⟨10667,by decide⟩) := by
  have hs : atomSpan ⟨10667,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10667,by decide⟩ = (⟨31152869497,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10667,by decide⟩ = (⟨2253567,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10667_0_0j0
  · exact n10667_0_0j1
  · exact n10667_0_0j2
  · exact n10667_0_0j3
  · exact n10667_0_0j4
  · exact n10667_0_0j5
  · exact n10667_0_0j6
  · exact n10667_0_0j7
  · exact n10667_0_0j8
  · exact n10667_0_0j9
  · exact n10667_0_0j10
private theorem n10668_0_0j0 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t0
private theorem n10668_0_0j1 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t1
private theorem n10668_0_0j2 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t2
private theorem n10668_0_0j3 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t3
private theorem n10668_0_0j5 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t5
private theorem n10668_0_0j6 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10668_0_0v (fun _ => activeSpan137) n10668_0_0t6
private theorem n10668_0_0j7 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t7
private theorem n10668_0_0j8 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t8
private theorem n10668_0_0j9 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10668_0_0v (by simp) n10668_0_0t9
private theorem n10668_0_0j4 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10668_valid endpointValue10669_valid endpointPass10668_4
private theorem n10668_0_0j10 : SpanFeatureComponent (atomOwner ⟨10668,by decide⟩) 137 (⟨2253567,3276800,by decide,by decide⟩ : ℚ) (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10668_valid endpointValue10669_valid endpointPass10668_10
theorem atomReplay10668 : Numerics.SpanFeatureBounds (atomOwner ⟨10668,by decide⟩) (atomSpan ⟨10668,by decide⟩) (atomLeft ⟨10668,by decide⟩) (atomRight ⟨10668,by decide⟩) := by
  have hs : atomSpan ⟨10668,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10668,by decide⟩ = (⟨2253567,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10668,by decide⟩ = (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10668_0_0j0
  · exact n10668_0_0j1
  · exact n10668_0_0j2
  · exact n10668_0_0j3
  · exact n10668_0_0j4
  · exact n10668_0_0j5
  · exact n10668_0_0j6
  · exact n10668_0_0j7
  · exact n10668_0_0j8
  · exact n10668_0_0j9
  · exact n10668_0_0j10
private theorem n10669_0_0j0 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t0
private theorem n10669_0_0j1 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t1
private theorem n10669_0_0j2 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t2
private theorem n10669_0_0j3 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t3
private theorem n10669_0_0j5 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t5
private theorem n10669_0_0j6 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10669_0_0v (fun _ => activeSpan137) n10669_0_0t6
private theorem n10669_0_0j7 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t7
private theorem n10669_0_0j8 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t8
private theorem n10669_0_0j9 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10669_0_0v (by simp) n10669_0_0t9
private theorem n10669_0_0j4 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10669_valid endpointValue10670_valid endpointPass10669_4
private theorem n10669_0_0j10 : SpanFeatureComponent (atomOwner ⟨10669,by decide⟩) 137 (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10669_valid endpointValue10670_valid endpointPass10669_10
theorem atomReplay10669 : Numerics.SpanFeatureBounds (atomOwner ⟨10669,by decide⟩) (atomSpan ⟨10669,by decide⟩) (atomLeft ⟨10669,by decide⟩) (atomRight ⟨10669,by decide⟩) := by
  have hs : atomSpan ⟨10669,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10669,by decide⟩ = (⟨1246150031,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10669,by decide⟩ = (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10669_0_0j0
  · exact n10669_0_0j1
  · exact n10669_0_0j2
  · exact n10669_0_0j3
  · exact n10669_0_0j4
  · exact n10669_0_0j5
  · exact n10669_0_0j6
  · exact n10669_0_0j7
  · exact n10669_0_0j8
  · exact n10669_0_0j9
  · exact n10669_0_0j10
private theorem n10670_0_0j0 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t0
private theorem n10670_0_0j1 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t1
private theorem n10670_0_0j2 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t2
private theorem n10670_0_0j3 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t3
private theorem n10670_0_0j5 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t5
private theorem n10670_0_0j6 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10670_0_0v (fun _ => activeSpan137) n10670_0_0t6
private theorem n10670_0_0j7 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t7
private theorem n10670_0_0j8 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t8
private theorem n10670_0_0j9 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10670_0_0v (by simp) n10670_0_0t9
private theorem n10670_0_0j4 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10670_valid endpointValue10671_valid endpointPass10670_4
private theorem n10670_0_0j10 : SpanFeatureComponent (atomOwner ⟨10670,by decide⟩) 137 (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10670_valid endpointValue10671_valid endpointPass10670_10
theorem atomReplay10670 : Numerics.SpanFeatureBounds (atomOwner ⟨10670,by decide⟩) (atomSpan ⟨10670,by decide⟩) (atomLeft ⟨10670,by decide⟩) (atomRight ⟨10670,by decide⟩) := by
  have hs : atomSpan ⟨10670,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10670,by decide⟩ = (⟨3894273899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10670,by decide⟩ = (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10670_0_0j0
  · exact n10670_0_0j1
  · exact n10670_0_0j2
  · exact n10670_0_0j3
  · exact n10670_0_0j4
  · exact n10670_0_0j5
  · exact n10670_0_0j6
  · exact n10670_0_0j7
  · exact n10670_0_0j8
  · exact n10670_0_0j9
  · exact n10670_0_0j10
private theorem n10671_0_0j0 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t0
private theorem n10671_0_0j1 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t1
private theorem n10671_0_0j2 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t2
private theorem n10671_0_0j3 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t3
private theorem n10671_0_0j5 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t5
private theorem n10671_0_0j6 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10671_0_0v (fun _ => activeSpan137) n10671_0_0t6
private theorem n10671_0_0j7 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t7
private theorem n10671_0_0j8 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t8
private theorem n10671_0_0j9 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10671_0_0v (by simp) n10671_0_0t9
private theorem n10671_0_0j4 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10671_valid endpointValue10672_valid endpointPass10671_4
private theorem n10671_0_0j10 : SpanFeatureComponent (atomOwner ⟨10671,by decide⟩) 137 (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) (⟨486797993,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10671_valid endpointValue10672_valid endpointPass10671_10
theorem atomReplay10671 : Numerics.SpanFeatureBounds (atomOwner ⟨10671,by decide⟩) (atomSpan ⟨10671,by decide⟩) (atomLeft ⟨10671,by decide⟩) (atomRight ⟨10671,by decide⟩) := by
  have hs : atomSpan ⟨10671,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10671,by decide⟩ = (⟨1153875239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10671,by decide⟩ = (⟨486797993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10671_0_0j0
  · exact n10671_0_0j1
  · exact n10671_0_0j2
  · exact n10671_0_0j3
  · exact n10671_0_0j4
  · exact n10671_0_0j5
  · exact n10671_0_0j6
  · exact n10671_0_0j7
  · exact n10671_0_0j8
  · exact n10671_0_0j9
  · exact n10671_0_0j10
private theorem n10672_0_0j0 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t0
private theorem n10672_0_0j1 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t1
private theorem n10672_0_0j2 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t2
private theorem n10672_0_0j3 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t3
private theorem n10672_0_0j5 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t5
private theorem n10672_0_0j6 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10672_0_0v (fun _ => activeSpan137) n10672_0_0t6
private theorem n10672_0_0j7 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t7
private theorem n10672_0_0j8 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t8
private theorem n10672_0_0j9 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10672_0_0v (by simp) n10672_0_0t9
private theorem n10672_0_0j4 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10672_valid endpointValue10673_valid endpointPass10672_4
private theorem n10672_0_0j10 : SpanFeatureComponent (atomOwner ⟨10672,by decide⟩) 137 (⟨486797993,707788800,by decide,by decide⟩ : ℚ) (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10672_valid endpointValue10673_valid endpointPass10672_10
theorem atomReplay10672 : Numerics.SpanFeatureBounds (atomOwner ⟨10672,by decide⟩) (atomSpan ⟨10672,by decide⟩) (atomLeft ⟨10672,by decide⟩) (atomRight ⟨10672,by decide⟩) := by
  have hs : atomSpan ⟨10672,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10672,by decide⟩ = (⟨486797993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10672,by decide⟩ = (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10672_0_0j0
  · exact n10672_0_0j1
  · exact n10672_0_0j2
  · exact n10672_0_0j3
  · exact n10672_0_0j4
  · exact n10672_0_0j5
  · exact n10672_0_0j6
  · exact n10672_0_0j7
  · exact n10672_0_0j8
  · exact n10672_0_0j9
  · exact n10672_0_0j10
private theorem n10673_0_0j0 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t0
private theorem n10673_0_0j1 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t1
private theorem n10673_0_0j2 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t2
private theorem n10673_0_0j3 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t3
private theorem n10673_0_0j5 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t5
private theorem n10673_0_0j6 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10673_0_0v (fun _ => activeSpan137) n10673_0_0t6
private theorem n10673_0_0j7 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t7
private theorem n10673_0_0j8 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t8
private theorem n10673_0_0j9 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10673_0_0v (by simp) n10673_0_0t9
private theorem n10673_0_0j4 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10673_valid endpointValue10674_valid endpointPass10673_4
private theorem n10673_0_0j10 : SpanFeatureComponent (atomOwner ⟨10673,by decide⟩) 137 (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) (⟨28848103,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10673_valid endpointValue10674_valid endpointPass10673_10
theorem atomReplay10673 : Numerics.SpanFeatureBounds (atomOwner ⟨10673,by decide⟩) (atomSpan ⟨10673,by decide⟩) (atomLeft ⟨10673,by decide⟩) (atomRight ⟨10673,by decide⟩) := by
  have hs : atomSpan ⟨10673,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10673,by decide⟩ = (⟨31155511483,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10673,by decide⟩ = (⟨28848103,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10673_0_0j0
  · exact n10673_0_0j1
  · exact n10673_0_0j2
  · exact n10673_0_0j3
  · exact n10673_0_0j4
  · exact n10673_0_0j5
  · exact n10673_0_0j6
  · exact n10673_0_0j7
  · exact n10673_0_0j8
  · exact n10673_0_0j9
  · exact n10673_0_0j10
private theorem n10674_0_0j0 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t0
private theorem n10674_0_0j1 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t1
private theorem n10674_0_0j2 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t2
private theorem n10674_0_0j3 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t3
private theorem n10674_0_0j5 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t5
private theorem n10674_0_0j6 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10674_0_0v (fun _ => activeSpan137) n10674_0_0t6
private theorem n10674_0_0j7 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t7
private theorem n10674_0_0j8 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t8
private theorem n10674_0_0j9 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10674_0_0v (by simp) n10674_0_0t9
private theorem n10674_0_0j4 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10674_valid endpointValue10675_valid endpointPass10674_4
private theorem n10674_0_0j10 : SpanFeatureComponent (atomOwner ⟨10674,by decide⟩) 137 (⟨28848103,41943040,by decide,by decide⟩ : ℚ) (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10674_valid endpointValue10675_valid endpointPass10674_10
theorem atomReplay10674 : Numerics.SpanFeatureBounds (atomOwner ⟨10674,by decide⟩) (atomSpan ⟨10674,by decide⟩) (atomLeft ⟨10674,by decide⟩) (atomRight ⟨10674,by decide⟩) := by
  have hs : atomSpan ⟨10674,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10674,by decide⟩ = (⟨28848103,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10674,by decide⟩ = (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10674_0_0j0
  · exact n10674_0_0j1
  · exact n10674_0_0j2
  · exact n10674_0_0j3
  · exact n10674_0_0j4
  · exact n10674_0_0j5
  · exact n10674_0_0j6
  · exact n10674_0_0j7
  · exact n10674_0_0j8
  · exact n10674_0_0j9
  · exact n10674_0_0j10
private theorem n10675_0_0j0 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t0
private theorem n10675_0_0j1 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t1
private theorem n10675_0_0j2 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t2
private theorem n10675_0_0j3 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t3
private theorem n10675_0_0j5 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t5
private theorem n10675_0_0j6 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10675_0_0v (fun _ => activeSpan137) n10675_0_0t6
private theorem n10675_0_0j7 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t7
private theorem n10675_0_0j8 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t8
private theorem n10675_0_0j9 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10675_0_0v (by simp) n10675_0_0t9
private theorem n10675_0_0j4 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10675_valid endpointValue10676_valid endpointPass10675_4
private theorem n10675_0_0j10 : SpanFeatureComponent (atomOwner ⟨10675,by decide⟩) 137 (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) (⟨950831,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10675_valid endpointValue10676_valid endpointPass10675_10
theorem atomReplay10675 : Numerics.SpanFeatureBounds (atomOwner ⟨10675,by decide⟩) (atomSpan ⟨10675,by decide⟩) (atomLeft ⟨10675,by decide⟩) (atomRight ⟨10675,by decide⟩) := by
  have hs : atomSpan ⟨10675,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10675,by decide⟩ = (⟨31156390817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10675,by decide⟩ = (⟨950831,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10675_0_0j0
  · exact n10675_0_0j1
  · exact n10675_0_0j2
  · exact n10675_0_0j3
  · exact n10675_0_0j4
  · exact n10675_0_0j5
  · exact n10675_0_0j6
  · exact n10675_0_0j7
  · exact n10675_0_0j8
  · exact n10675_0_0j9
  · exact n10675_0_0j10
private theorem n10676_0_0j0 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t0
private theorem n10676_0_0j1 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t1
private theorem n10676_0_0j2 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t2
private theorem n10676_0_0j3 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t3
private theorem n10676_0_0j5 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t5
private theorem n10676_0_0j6 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10676_0_0v (fun _ => activeSpan137) n10676_0_0t6
private theorem n10676_0_0j7 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t7
private theorem n10676_0_0j8 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t8
private theorem n10676_0_0j9 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10676_0_0v (by simp) n10676_0_0t9
private theorem n10676_0_0j4 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10676_valid endpointValue10677_valid endpointPass10676_4
private theorem n10676_0_0j10 : SpanFeatureComponent (atomOwner ⟨10676,by decide⟩) 137 (⟨950831,1382400,by decide,by decide⟩ : ℚ) (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10676_valid endpointValue10677_valid endpointPass10676_10
theorem atomReplay10676 : Numerics.SpanFeatureBounds (atomOwner ⟨10676,by decide⟩) (atomSpan ⟨10676,by decide⟩) (atomLeft ⟨10676,by decide⟩) (atomRight ⟨10676,by decide⟩) := by
  have hs : atomSpan ⟨10676,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10676,by decide⟩ = (⟨950831,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10676,by decide⟩ = (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10676_0_0j0
  · exact n10676_0_0j1
  · exact n10676_0_0j2
  · exact n10676_0_0j3
  · exact n10676_0_0j4
  · exact n10676_0_0j5
  · exact n10676_0_0j6
  · exact n10676_0_0j7
  · exact n10676_0_0j8
  · exact n10676_0_0j9
  · exact n10676_0_0j10
private theorem n10677_0_0j0 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t0
private theorem n10677_0_0j1 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t1
private theorem n10677_0_0j2 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t2
private theorem n10677_0_0j3 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t3
private theorem n10677_0_0j5 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t5
private theorem n10677_0_0j6 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10677_0_0v (fun _ => activeSpan137) n10677_0_0t6
private theorem n10677_0_0j7 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t7
private theorem n10677_0_0j8 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t8
private theorem n10677_0_0j9 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10677_0_0v (by simp) n10677_0_0t9
private theorem n10677_0_0j4 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10677_valid endpointValue10678_valid endpointPass10677_4
private theorem n10677_0_0j10 : SpanFeatureComponent (atomOwner ⟨10677,by decide⟩) 137 (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10677_valid endpointValue10678_valid endpointPass10677_10
theorem atomReplay10677 : Numerics.SpanFeatureBounds (atomOwner ⟨10677,by decide⟩) (atomSpan ⟨10677,by decide⟩) (atomLeft ⟨10677,by decide⟩) (atomRight ⟨10677,by decide⟩) := by
  have hs : atomSpan ⟨10677,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10677,by decide⟩ = (⟨1153972941,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10677,by decide⟩ = (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10677_0_0j0
  · exact n10677_0_0j1
  · exact n10677_0_0j2
  · exact n10677_0_0j3
  · exact n10677_0_0j4
  · exact n10677_0_0j5
  · exact n10677_0_0j6
  · exact n10677_0_0j7
  · exact n10677_0_0j8
  · exact n10677_0_0j9
  · exact n10677_0_0j10
private theorem n10678_0_0j0 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t0
private theorem n10678_0_0j1 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t1
private theorem n10678_0_0j2 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t2
private theorem n10678_0_0j3 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t3
private theorem n10678_0_0j5 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t5
private theorem n10678_0_0j6 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10678_0_0v (fun _ => activeSpan137) n10678_0_0t6
private theorem n10678_0_0j7 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t7
private theorem n10678_0_0j8 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t8
private theorem n10678_0_0j9 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10678_0_0v (by simp) n10678_0_0t9
private theorem n10678_0_0j4 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10678_valid endpointValue10679_valid endpointPass10678_4
private theorem n10678_0_0j10 : SpanFeatureComponent (atomOwner ⟨10678,by decide⟩) 137 (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10678_valid endpointValue10679_valid endpointPass10678_10
theorem atomReplay10678 : Numerics.SpanFeatureBounds (atomOwner ⟨10678,by decide⟩) (atomSpan ⟨10678,by decide⟩) (atomLeft ⟨10678,by decide⟩) (atomRight ⟨10678,by decide⟩) := by
  have hs : atomSpan ⟨10678,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10678,by decide⟩ = (⟨3894713551,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10678,by decide⟩ = (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10678_0_0j0
  · exact n10678_0_0j1
  · exact n10678_0_0j2
  · exact n10678_0_0j3
  · exact n10678_0_0j4
  · exact n10678_0_0j5
  · exact n10678_0_0j6
  · exact n10678_0_0j7
  · exact n10678_0_0j8
  · exact n10678_0_0j9
  · exact n10678_0_0j10
private theorem n10679_0_0j0 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t0
private theorem n10679_0_0j1 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t1
private theorem n10679_0_0j2 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t2
private theorem n10679_0_0j3 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t3
private theorem n10679_0_0j5 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t5
private theorem n10679_0_0j6 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10679_0_0v (fun _ => activeSpan137) n10679_0_0t6
private theorem n10679_0_0j7 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t7
private theorem n10679_0_0j8 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t8
private theorem n10679_0_0j9 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10679_0_0v (by simp) n10679_0_0t9
private theorem n10679_0_0j4 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10679_valid endpointValue10680_valid endpointPass10679_4
private theorem n10679_0_0j10 : SpanFeatureComponent (atomOwner ⟨10679,by decide⟩) 137 (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) (⟨18031589,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10679_valid endpointValue10680_valid endpointPass10679_10
theorem atomReplay10679 : Numerics.SpanFeatureBounds (atomOwner ⟨10679,by decide⟩) (atomSpan ⟨10679,by decide⟩) (atomLeft ⟨10679,by decide⟩) (atomRight ⟨10679,by decide⟩) := by
  have hs : atomSpan ⟨10679,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10679,by decide⟩ = (⟨6231629441,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10679,by decide⟩ = (⟨18031589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10679_0_0j0
  · exact n10679_0_0j1
  · exact n10679_0_0j2
  · exact n10679_0_0j3
  · exact n10679_0_0j4
  · exact n10679_0_0j5
  · exact n10679_0_0j6
  · exact n10679_0_0j7
  · exact n10679_0_0j8
  · exact n10679_0_0j9
  · exact n10679_0_0j10
private theorem n10680_0_0j0 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t0
private theorem n10680_0_0j1 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t1
private theorem n10680_0_0j2 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t2
private theorem n10680_0_0j3 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t3
private theorem n10680_0_0j5 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t5
private theorem n10680_0_0j6 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10680_0_0v (fun _ => activeSpan137) n10680_0_0t6
private theorem n10680_0_0j7 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t7
private theorem n10680_0_0j8 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t8
private theorem n10680_0_0j9 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10680_0_0v (by simp) n10680_0_0t9
private theorem n10680_0_0j4 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10680_valid endpointValue10681_valid endpointPass10680_4
private theorem n10680_0_0j10 : SpanFeatureComponent (atomOwner ⟨10680,by decide⟩) 137 (⟨18031589,26214400,by decide,by decide⟩ : ℚ) (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10680_valid endpointValue10681_valid endpointPass10680_10
theorem atomReplay10680 : Numerics.SpanFeatureBounds (atomOwner ⟨10680,by decide⟩) (atomSpan ⟨10680,by decide⟩) (atomLeft ⟨10680,by decide⟩) (atomRight ⟨10680,by decide⟩) := by
  have hs : atomSpan ⟨10680,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10680,by decide⟩ = (⟨18031589,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10680,by decide⟩ = (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10680_0_0j0
  · exact n10680_0_0j1
  · exact n10680_0_0j2
  · exact n10680_0_0j3
  · exact n10680_0_0j4
  · exact n10680_0_0j5
  · exact n10680_0_0j6
  · exact n10680_0_0j7
  · exact n10680_0_0j8
  · exact n10680_0_0j9
  · exact n10680_0_0j10
private theorem n10681_0_0j0 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t0
private theorem n10681_0_0j1 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t1
private theorem n10681_0_0j2 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t2
private theorem n10681_0_0j3 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t3
private theorem n10681_0_0j5 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t5
private theorem n10681_0_0j6 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10681_0_0v (fun _ => activeSpan137) n10681_0_0t6
private theorem n10681_0_0j7 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t7
private theorem n10681_0_0j8 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t8
private theorem n10681_0_0j9 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10681_0_0v (by simp) n10681_0_0t9
private theorem n10681_0_0j4 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10681_valid endpointValue10682_valid endpointPass10681_4
private theorem n10681_0_0j10 : SpanFeatureComponent (atomOwner ⟨10681,by decide⟩) 137 (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10681_valid endpointValue10682_valid endpointPass10681_10
theorem atomReplay10681 : Numerics.SpanFeatureBounds (atomOwner ⟨10681,by decide⟩) (atomSpan ⟨10681,by decide⟩) (atomLeft ⟨10681,by decide⟩) (atomRight ⟨10681,by decide⟩) := by
  have hs : atomSpan ⟨10681,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10681,by decide⟩ = (⟨31159024163,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10681,by decide⟩ = (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10681_0_0j0
  · exact n10681_0_0j1
  · exact n10681_0_0j2
  · exact n10681_0_0j3
  · exact n10681_0_0j4
  · exact n10681_0_0j5
  · exact n10681_0_0j6
  · exact n10681_0_0j7
  · exact n10681_0_0j8
  · exact n10681_0_0j9
  · exact n10681_0_0j10
private theorem n10682_0_0j0 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t0
private theorem n10682_0_0j1 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t1
private theorem n10682_0_0j2 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t2
private theorem n10682_0_0j3 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t3
private theorem n10682_0_0j5 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t5
private theorem n10682_0_0j6 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10682_0_0v (fun _ => activeSpan137) n10682_0_0t6
private theorem n10682_0_0j7 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t7
private theorem n10682_0_0j8 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t8
private theorem n10682_0_0j9 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10682_0_0v (by simp) n10682_0_0t9
private theorem n10682_0_0j4 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10682_valid endpointValue10683_valid endpointPass10682_4
private theorem n10682_0_0j10 : SpanFeatureComponent (atomOwner ⟨10682,by decide⟩) 137 (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10682_valid endpointValue10683_valid endpointPass10682_10
theorem atomReplay10682 : Numerics.SpanFeatureBounds (atomOwner ⟨10682,by decide⟩) (atomSpan ⟨10682,by decide⟩) (atomLeft ⟨10682,by decide⟩) (atomRight ⟨10682,by decide⟩) := by
  have hs : atomSpan ⟨10682,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10682,by decide⟩ = (⟨3894932789,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10682,by decide⟩ = (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10682_0_0j0
  · exact n10682_0_0j1
  · exact n10682_0_0j2
  · exact n10682_0_0j3
  · exact n10682_0_0j4
  · exact n10682_0_0j5
  · exact n10682_0_0j6
  · exact n10682_0_0j7
  · exact n10682_0_0j8
  · exact n10682_0_0j9
  · exact n10682_0_0j10
private theorem n10683_0_0j0 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t0
private theorem n10683_0_0j1 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t1
private theorem n10683_0_0j2 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t2
private theorem n10683_0_0j3 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t3
private theorem n10683_0_0j5 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t5
private theorem n10683_0_0j6 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10683_0_0v (fun _ => activeSpan137) n10683_0_0t6
private theorem n10683_0_0j7 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t7
private theorem n10683_0_0j8 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t8
private theorem n10683_0_0j9 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10683_0_0v (by simp) n10683_0_0t9
private theorem n10683_0_0j4 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10683_valid endpointValue10684_valid endpointPass10683_4
private theorem n10683_0_0j10 : SpanFeatureComponent (atomOwner ⟨10683,by decide⟩) 137 (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) (⟨12172007,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10683_valid endpointValue10684_valid endpointPass10683_10
theorem atomReplay10683 : Numerics.SpanFeatureBounds (atomOwner ⟨10683,by decide⟩) (atomSpan ⟨10683,by decide⟩) (atomLeft ⟨10683,by decide⟩) (atomRight ⟨10683,by decide⟩) := by
  have hs : atomSpan ⟨10683,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10683,by decide⟩ = (⟨1154070379,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10683,by decide⟩ = (⟨12172007,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10683_0_0j0
  · exact n10683_0_0j1
  · exact n10683_0_0j2
  · exact n10683_0_0j3
  · exact n10683_0_0j4
  · exact n10683_0_0j5
  · exact n10683_0_0j6
  · exact n10683_0_0j7
  · exact n10683_0_0j8
  · exact n10683_0_0j9
  · exact n10683_0_0j10
private theorem n10684_0_0j0 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t0
private theorem n10684_0_0j1 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t1
private theorem n10684_0_0j2 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t2
private theorem n10684_0_0j3 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t3
private theorem n10684_0_0j5 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t5
private theorem n10684_0_0j6 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10684_0_0v (fun _ => activeSpan137) n10684_0_0t6
private theorem n10684_0_0j7 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t7
private theorem n10684_0_0j8 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t8
private theorem n10684_0_0j9 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10684_0_0v (by simp) n10684_0_0t9
private theorem n10684_0_0j4 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10684_valid endpointValue10685_valid endpointPass10684_4
private theorem n10684_0_0j10 : SpanFeatureComponent (atomOwner ⟨10684,by decide⟩) 137 (⟨12172007,17694720,by decide,by decide⟩ : ℚ) (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10684_valid endpointValue10685_valid endpointPass10684_10
theorem atomReplay10684 : Numerics.SpanFeatureBounds (atomOwner ⟨10684,by decide⟩) (atomSpan ⟨10684,by decide⟩) (atomLeft ⟨10684,by decide⟩) (atomRight ⟨10684,by decide⟩) := by
  have hs : atomSpan ⟨10684,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10684,by decide⟩ = (⟨12172007,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10684,by decide⟩ = (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10684_0_0j0
  · exact n10684_0_0j1
  · exact n10684_0_0j2
  · exact n10684_0_0j3
  · exact n10684_0_0j4
  · exact n10684_0_0j5
  · exact n10684_0_0j6
  · exact n10684_0_0j7
  · exact n10684_0_0j8
  · exact n10684_0_0j9
  · exact n10684_0_0j10
private theorem n10685_0_0j0 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t0
private theorem n10685_0_0j1 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t1
private theorem n10685_0_0j2 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t2
private theorem n10685_0_0j3 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t3
private theorem n10685_0_0j5 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t5
private theorem n10685_0_0j6 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10685_0_0v (fun _ => activeSpan137) n10685_0_0t6
private theorem n10685_0_0j7 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t7
private theorem n10685_0_0j8 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t8
private theorem n10685_0_0j9 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10685_0_0v (by simp) n10685_0_0t9
private theorem n10685_0_0j4 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10685_valid endpointValue10686_valid endpointPass10685_4
private theorem n10685_0_0j10 : SpanFeatureComponent (atomOwner ⟨10685,by decide⟩) 137 (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) (⟨144264873,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10685_valid endpointValue10686_valid endpointPass10685_10
theorem atomReplay10685 : Numerics.SpanFeatureBounds (atomOwner ⟨10685,by decide⟩) (atomSpan ⟨10685,by decide⟩) (atomLeft ⟨10685,by decide⟩) (atomRight ⟨10685,by decide⟩) := by
  have hs : atomSpan ⟨10685,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10685,by decide⟩ = (⟨31160775367,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10685,by decide⟩ = (⟨144264873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10685_0_0j0
  · exact n10685_0_0j1
  · exact n10685_0_0j2
  · exact n10685_0_0j3
  · exact n10685_0_0j4
  · exact n10685_0_0j5
  · exact n10685_0_0j6
  · exact n10685_0_0j7
  · exact n10685_0_0j8
  · exact n10685_0_0j9
  · exact n10685_0_0j10
private theorem n10686_0_0j0 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t0
private theorem n10686_0_0j1 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t1
private theorem n10686_0_0j2 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t2
private theorem n10686_0_0j3 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t3
private theorem n10686_0_0j5 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t5
private theorem n10686_0_0j6 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10686_0_0v (fun _ => activeSpan137) n10686_0_0t6
private theorem n10686_0_0j7 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t7
private theorem n10686_0_0j8 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t8
private theorem n10686_0_0j9 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10686_0_0v (by simp) n10686_0_0t9
private theorem n10686_0_0j4 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10686_valid endpointValue10687_valid endpointPass10686_4
private theorem n10686_0_0j10 : SpanFeatureComponent (atomOwner ⟨10686,by decide⟩) 137 (⟨144264873,209715200,by decide,by decide⟩ : ℚ) (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10686_valid endpointValue10687_valid endpointPass10686_10
theorem atomReplay10686 : Numerics.SpanFeatureBounds (atomOwner ⟨10686,by decide⟩) (atomSpan ⟨10686,by decide⟩) (atomLeft ⟨10686,by decide⟩) (atomRight ⟨10686,by decide⟩) := by
  have hs : atomSpan ⟨10686,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10686,by decide⟩ = (⟨144264873,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10686,by decide⟩ = (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10686_0_0j0
  · exact n10686_0_0j1
  · exact n10686_0_0j2
  · exact n10686_0_0j3
  · exact n10686_0_0j4
  · exact n10686_0_0j5
  · exact n10686_0_0j6
  · exact n10686_0_0j7
  · exact n10686_0_0j8
  · exact n10686_0_0j9
  · exact n10686_0_0j10
private theorem n10687_0_0j0 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t0
private theorem n10687_0_0j1 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t1
private theorem n10687_0_0j2 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t2
private theorem n10687_0_0j3 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t3
private theorem n10687_0_0j5 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t5
private theorem n10687_0_0j6 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10687_0_0v (fun _ => activeSpan137) n10687_0_0t6
private theorem n10687_0_0j7 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t7
private theorem n10687_0_0j8 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t8
private theorem n10687_0_0j9 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10687_0_0v (by simp) n10687_0_0t9
private theorem n10687_0_0j4 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10687_valid endpointValue10688_valid endpointPass10687_4
private theorem n10687_0_0j10 : SpanFeatureComponent (atomOwner ⟨10687,by decide⟩) 137 (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) (⟨486907597,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10687_valid endpointValue10688_valid endpointPass10687_10
theorem atomReplay10687 : Numerics.SpanFeatureBounds (atomOwner ⟨10687,by decide⟩) (atomSpan ⟨10687,by decide⟩) (atomLeft ⟨10687,by decide⟩) (atomRight ⟨10687,by decide⟩) := by
  have hs : atomSpan ⟨10687,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10687,by decide⟩ = (⟨31161649517,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10687,by decide⟩ = (⟨486907597,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10687_0_0j0
  · exact n10687_0_0j1
  · exact n10687_0_0j2
  · exact n10687_0_0j3
  · exact n10687_0_0j4
  · exact n10687_0_0j5
  · exact n10687_0_0j6
  · exact n10687_0_0j7
  · exact n10687_0_0j8
  · exact n10687_0_0j9
  · exact n10687_0_0j10

theorem replayPart333 : CoversIndices AtomReplayed 10656 10688 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10656 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10656
  · intro h
    exact atomReplay10657
  · intro h
    exact atomReplay10658
  · intro h
    exact atomReplay10659
  · intro h
    exact atomReplay10660
  · intro h
    exact atomReplay10661
  · intro h
    exact atomReplay10662
  · intro h
    exact atomReplay10663
  · intro h
    exact atomReplay10664
  · intro h
    exact atomReplay10665
  · intro h
    exact atomReplay10666
  · intro h
    exact atomReplay10667
  · intro h
    exact atomReplay10668
  · intro h
    exact atomReplay10669
  · intro h
    exact atomReplay10670
  · intro h
    exact atomReplay10671
  · intro h
    exact atomReplay10672
  · intro h
    exact atomReplay10673
  · intro h
    exact atomReplay10674
  · intro h
    exact atomReplay10675
  · intro h
    exact atomReplay10676
  · intro h
    exact atomReplay10677
  · intro h
    exact atomReplay10678
  · intro h
    exact atomReplay10679
  · intro h
    exact atomReplay10680
  · intro h
    exact atomReplay10681
  · intro h
    exact atomReplay10682
  · intro h
    exact atomReplay10683
  · intro h
    exact atomReplay10684
  · intro h
    exact atomReplay10685
  · intro h
    exact atomReplay10686
  · intro h
    exact atomReplay10687
end Frankl.CertificateFeature
