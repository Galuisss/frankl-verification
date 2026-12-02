import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part130
import Frankl.CertificateFeatureReplay.Part128
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4160_0_0j0 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t0
private theorem n4160_0_0j1 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t1
private theorem n4160_0_0j2 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t2
private theorem n4160_0_0j3 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t3
private theorem n4160_0_0j5 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t5
private theorem n4160_0_0j6 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4160_0_0v (fun _ => activeSpan126) n4160_0_0t6
private theorem n4160_0_0j7 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t7
private theorem n4160_0_0j8 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t8
private theorem n4160_0_0j9 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4160_0_0v (by simp) n4160_0_0t9
private theorem n4160_0_0j4 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4160_valid endpointValue4161_valid endpointPass4160_4
private theorem n4160_0_0j10 : SpanFeatureComponent (atomOwner ⟨4160,by decide⟩) 126 (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) (⟨2079693,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4160_valid endpointValue4161_valid endpointPass4160_10
theorem atomReplay4160 : Numerics.SpanFeatureBounds (atomOwner ⟨4160,by decide⟩) (atomSpan ⟨4160,by decide⟩) (atomLeft ⟨4160,by decide⟩) (atomRight ⟨4160,by decide⟩) := by
  have hs : atomSpan ⟨4160,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4160,by decide⟩ = (⟨28749441961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4160,by decide⟩ = (⟨2079693,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4160_0_0j0
  · exact n4160_0_0j1
  · exact n4160_0_0j2
  · exact n4160_0_0j3
  · exact n4160_0_0j4
  · exact n4160_0_0j5
  · exact n4160_0_0j6
  · exact n4160_0_0j7
  · exact n4160_0_0j8
  · exact n4160_0_0j9
  · exact n4160_0_0j10
private theorem n4161_0_0j0 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t0
private theorem n4161_0_0j1 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t1
private theorem n4161_0_0j2 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t2
private theorem n4161_0_0j3 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t3
private theorem n4161_0_0j5 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t5
private theorem n4161_0_0j6 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4161_0_0v (fun _ => activeSpan126) n4161_0_0t6
private theorem n4161_0_0j7 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t7
private theorem n4161_0_0j8 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t8
private theorem n4161_0_0j9 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4161_0_0v (by simp) n4161_0_0t9
private theorem n4161_0_0j4 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4161_valid endpointValue4162_valid endpointPass4161_4
private theorem n4161_0_0j10 : SpanFeatureComponent (atomOwner ⟨4161,by decide⟩) 126 (⟨2079693,3276800,by decide,by decide⟩ : ℚ) (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4161_valid endpointValue4162_valid endpointPass4161_10
theorem atomReplay4161 : Numerics.SpanFeatureBounds (atomOwner ⟨4161,by decide⟩) (atomSpan ⟨4161,by decide⟩) (atomLeft ⟨4161,by decide⟩) (atomRight ⟨4161,by decide⟩) := by
  have hs : atomSpan ⟨4161,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4161,by decide⟩ = (⟨2079693,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4161,by decide⟩ = (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4161_0_0j0
  · exact n4161_0_0j1
  · exact n4161_0_0j2
  · exact n4161_0_0j3
  · exact n4161_0_0j4
  · exact n4161_0_0j5
  · exact n4161_0_0j6
  · exact n4161_0_0j7
  · exact n4161_0_0j8
  · exact n4161_0_0j9
  · exact n4161_0_0j10
private theorem n4162_0_0j0 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t0
private theorem n4162_0_0j1 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t1
private theorem n4162_0_0j2 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t2
private theorem n4162_0_0j3 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t3
private theorem n4162_0_0j5 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t5
private theorem n4162_0_0j6 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4162_0_0v (fun _ => activeSpan126) n4162_0_0t6
private theorem n4162_0_0j7 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t7
private theorem n4162_0_0j8 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t8
private theorem n4162_0_0j9 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4162_0_0v (by simp) n4162_0_0t9
private theorem n4162_0_0j4 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4162_valid endpointValue4163_valid endpointPass4162_4
private theorem n4162_0_0j10 : SpanFeatureComponent (atomOwner ⟨4162,by decide⟩) 126 (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4162_valid endpointValue4163_valid endpointPass4162_10
theorem atomReplay4162 : Numerics.SpanFeatureBounds (atomOwner ⟨4162,by decide⟩) (atomSpan ⟨4162,by decide⟩) (atomLeft ⟨4162,by decide⟩) (atomRight ⟨4162,by decide⟩) := by
  have hs : atomSpan ⟨4162,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4162,by decide⟩ = (⟨28749908519,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4162,by decide⟩ = (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4162_0_0j0
  · exact n4162_0_0j1
  · exact n4162_0_0j2
  · exact n4162_0_0j3
  · exact n4162_0_0j4
  · exact n4162_0_0j5
  · exact n4162_0_0j6
  · exact n4162_0_0j7
  · exact n4162_0_0j8
  · exact n4162_0_0j9
  · exact n4162_0_0j10
private theorem n4163_0_0j0 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t0
private theorem n4163_0_0j1 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t1
private theorem n4163_0_0j2 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t2
private theorem n4163_0_0j3 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t3
private theorem n4163_0_0j5 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t5
private theorem n4163_0_0j6 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4163_0_0v (fun _ => activeSpan126) n4163_0_0t6
private theorem n4163_0_0j7 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t7
private theorem n4163_0_0j8 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t8
private theorem n4163_0_0j9 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4163_0_0v (by simp) n4163_0_0t9
private theorem n4163_0_0j4 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4163_valid endpointValue4164_valid endpointPass4163_4
private theorem n4163_0_0j10 : SpanFeatureComponent (atomOwner ⟨4163,by decide⟩) 126 (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4163_valid endpointValue4164_valid endpointPass4163_10
theorem atomReplay4163 : Numerics.SpanFeatureBounds (atomOwner ⟨4163,by decide⟩) (atomSpan ⟨4163,by decide⟩) (atomLeft ⟨4163,by decide⟩) (atomRight ⟨4163,by decide⟩) := by
  have hs : atomSpan ⟨4163,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4163,by decide⟩ = (⟨3593767427,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4163,by decide⟩ = (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4163_0_0j0
  · exact n4163_0_0j1
  · exact n4163_0_0j2
  · exact n4163_0_0j3
  · exact n4163_0_0j4
  · exact n4163_0_0j5
  · exact n4163_0_0j6
  · exact n4163_0_0j7
  · exact n4163_0_0j8
  · exact n4163_0_0j9
  · exact n4163_0_0j10
private theorem n4164_0_0j0 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t0
private theorem n4164_0_0j1 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t1
private theorem n4164_0_0j2 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t2
private theorem n4164_0_0j3 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t3
private theorem n4164_0_0j5 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t5
private theorem n4164_0_0j6 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4164_0_0v (fun _ => activeSpan126) n4164_0_0t6
private theorem n4164_0_0j7 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t7
private theorem n4164_0_0j8 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t8
private theorem n4164_0_0j9 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4164_0_0v (by simp) n4164_0_0t9
private theorem n4164_0_0j4 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4164_valid endpointValue4165_valid endpointPass4164_4
private theorem n4164_0_0j10 : SpanFeatureComponent (atomOwner ⟨4164,by decide⟩) 126 (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) (⟨449228069,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4164_valid endpointValue4165_valid endpointPass4164_10
theorem atomReplay4164 : Numerics.SpanFeatureBounds (atomOwner ⟨4164,by decide⟩) (atomSpan ⟨4164,by decide⟩) (atomLeft ⟨4164,by decide⟩) (atomRight ⟨4164,by decide⟩) := by
  have hs : atomSpan ⟨4164,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4164,by decide⟩ = (⟨1064828471,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4164,by decide⟩ = (⟨449228069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4164_0_0j0
  · exact n4164_0_0j1
  · exact n4164_0_0j2
  · exact n4164_0_0j3
  · exact n4164_0_0j4
  · exact n4164_0_0j5
  · exact n4164_0_0j6
  · exact n4164_0_0j7
  · exact n4164_0_0j8
  · exact n4164_0_0j9
  · exact n4164_0_0j10
private theorem n4165_0_0j0 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t0
private theorem n4165_0_0j1 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t1
private theorem n4165_0_0j2 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t2
private theorem n4165_0_0j3 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t3
private theorem n4165_0_0j5 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t5
private theorem n4165_0_0j6 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4165_0_0v (fun _ => activeSpan126) n4165_0_0t6
private theorem n4165_0_0j7 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t7
private theorem n4165_0_0j8 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t8
private theorem n4165_0_0j9 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4165_0_0v (by simp) n4165_0_0t9
private theorem n4165_0_0j4 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4165_valid endpointValue4166_valid endpointPass4165_4
private theorem n4165_0_0j10 : SpanFeatureComponent (atomOwner ⟨4165,by decide⟩) 126 (⟨449228069,707788800,by decide,by decide⟩ : ℚ) (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4165_valid endpointValue4166_valid endpointPass4165_10
theorem atomReplay4165 : Numerics.SpanFeatureBounds (atomOwner ⟨4165,by decide⟩) (atomSpan ⟨4165,by decide⟩) (atomLeft ⟨4165,by decide⟩) (atomRight ⟨4165,by decide⟩) := by
  have hs : atomSpan ⟨4165,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4165,by decide⟩ = (⟨449228069,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4165,by decide⟩ = (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4165_0_0j0
  · exact n4165_0_0j1
  · exact n4165_0_0j2
  · exact n4165_0_0j3
  · exact n4165_0_0j4
  · exact n4165_0_0j5
  · exact n4165_0_0j6
  · exact n4165_0_0j7
  · exact n4165_0_0j8
  · exact n4165_0_0j9
  · exact n4165_0_0j10
private theorem n4166_0_0j0 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t0
private theorem n4166_0_0j1 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t1
private theorem n4166_0_0j2 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t2
private theorem n4166_0_0j3 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t3
private theorem n4166_0_0j5 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t5
private theorem n4166_0_0j6 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4166_0_0v (fun _ => activeSpan126) n4166_0_0t6
private theorem n4166_0_0j7 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t7
private theorem n4166_0_0j8 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t8
private theorem n4166_0_0j9 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4166_0_0v (by simp) n4166_0_0t9
private theorem n4166_0_0j4 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4166_valid endpointValue4167_valid endpointPass4166_4
private theorem n4166_0_0j10 : SpanFeatureComponent (atomOwner ⟨4166,by decide⟩) 126 (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) (⟨133106699,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4166_valid endpointValue4167_valid endpointPass4166_10
theorem atomReplay4166 : Numerics.SpanFeatureBounds (atomOwner ⟨4166,by decide⟩) (atomSpan ⟨4166,by decide⟩) (atomLeft ⟨4166,by decide⟩) (atomRight ⟨4166,by decide⟩) := by
  have hs : atomSpan ⟨4166,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4166,by decide⟩ = (⟨28750822507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4166,by decide⟩ = (⟨133106699,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4166_0_0j0
  · exact n4166_0_0j1
  · exact n4166_0_0j2
  · exact n4166_0_0j3
  · exact n4166_0_0j4
  · exact n4166_0_0j5
  · exact n4166_0_0j6
  · exact n4166_0_0j7
  · exact n4166_0_0j8
  · exact n4166_0_0j9
  · exact n4166_0_0j10
private theorem n4167_0_0j0 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t0
private theorem n4167_0_0j1 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t1
private theorem n4167_0_0j2 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t2
private theorem n4167_0_0j3 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t3
private theorem n4167_0_0j5 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t5
private theorem n4167_0_0j6 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4167_0_0v (fun _ => activeSpan126) n4167_0_0t6
private theorem n4167_0_0j7 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t7
private theorem n4167_0_0j8 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t8
private theorem n4167_0_0j9 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4167_0_0v (by simp) n4167_0_0t9
private theorem n4167_0_0j4 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4167_valid endpointValue4168_valid endpointPass4167_4
private theorem n4167_0_0j10 : SpanFeatureComponent (atomOwner ⟨4167,by decide⟩) 126 (⟨133106699,209715200,by decide,by decide⟩ : ℚ) (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4167_valid endpointValue4168_valid endpointPass4167_10
theorem atomReplay4167 : Numerics.SpanFeatureBounds (atomOwner ⟨4167,by decide⟩) (atomSpan ⟨4167,by decide⟩) (atomLeft ⟨4167,by decide⟩) (atomRight ⟨4167,by decide⟩) := by
  have hs : atomSpan ⟨4167,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4167,by decide⟩ = (⟨133106699,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4167,by decide⟩ = (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4167_0_0j0
  · exact n4167_0_0j1
  · exact n4167_0_0j2
  · exact n4167_0_0j3
  · exact n4167_0_0j4
  · exact n4167_0_0j5
  · exact n4167_0_0j6
  · exact n4167_0_0j7
  · exact n4167_0_0j8
  · exact n4167_0_0j9
  · exact n4167_0_0j10
private theorem n4168_0_0j0 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t0
private theorem n4168_0_0j1 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t1
private theorem n4168_0_0j2 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t2
private theorem n4168_0_0j3 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t3
private theorem n4168_0_0j5 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t5
private theorem n4168_0_0j6 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4168_0_0v (fun _ => activeSpan126) n4168_0_0t6
private theorem n4168_0_0j7 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t7
private theorem n4168_0_0j8 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t8
private theorem n4168_0_0j9 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4168_0_0v (by simp) n4168_0_0t9
private theorem n4168_0_0j4 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4168_valid endpointValue4169_valid endpointPass4168_4
private theorem n4168_0_0j10 : SpanFeatureComponent (atomOwner ⟨4168,by decide⟩) 126 (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) (⟨7019407,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4168_valid endpointValue4169_valid endpointPass4168_10
theorem atomReplay4168 : Numerics.SpanFeatureBounds (atomOwner ⟨4168,by decide⟩) (atomSpan ⟨4168,by decide⟩) (atomLeft ⟨4168,by decide⟩) (atomRight ⟨4168,by decide⟩) := by
  have hs : atomSpan ⟨4168,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4168,by decide⟩ = (⟨28751269841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4168,by decide⟩ = (⟨7019407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4168_0_0j0
  · exact n4168_0_0j1
  · exact n4168_0_0j2
  · exact n4168_0_0j3
  · exact n4168_0_0j4
  · exact n4168_0_0j5
  · exact n4168_0_0j6
  · exact n4168_0_0j7
  · exact n4168_0_0j8
  · exact n4168_0_0j9
  · exact n4168_0_0j10
private theorem n4169_0_0j0 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t0
private theorem n4169_0_0j1 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t1
private theorem n4169_0_0j2 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t2
private theorem n4169_0_0j3 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t3
private theorem n4169_0_0j5 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t5
private theorem n4169_0_0j6 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4169_0_0v (fun _ => activeSpan126) n4169_0_0t6
private theorem n4169_0_0j7 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t7
private theorem n4169_0_0j8 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t8
private theorem n4169_0_0j9 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4169_0_0v (by simp) n4169_0_0t9
private theorem n4169_0_0j4 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4169_valid endpointValue4170_valid endpointPass4169_4
private theorem n4169_0_0j10 : SpanFeatureComponent (atomOwner ⟨4169,by decide⟩) 126 (⟨7019407,11059200,by decide,by decide⟩ : ℚ) (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4169_valid endpointValue4170_valid endpointPass4169_10
theorem atomReplay4169 : Numerics.SpanFeatureBounds (atomOwner ⟨4169,by decide⟩) (atomSpan ⟨4169,by decide⟩) (atomLeft ⟨4169,by decide⟩) (atomRight ⟨4169,by decide⟩) := by
  have hs : atomSpan ⟨4169,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4169,by decide⟩ = (⟨7019407,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4169,by decide⟩ = (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4169_0_0j0
  · exact n4169_0_0j1
  · exact n4169_0_0j2
  · exact n4169_0_0j3
  · exact n4169_0_0j4
  · exact n4169_0_0j5
  · exact n4169_0_0j6
  · exact n4169_0_0j7
  · exact n4169_0_0j8
  · exact n4169_0_0j9
  · exact n4169_0_0j10
private theorem n4170_0_0j0 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t0
private theorem n4170_0_0j1 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t1
private theorem n4170_0_0j2 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t2
private theorem n4170_0_0j3 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t3
private theorem n4170_0_0j5 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t5
private theorem n4170_0_0j6 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4170_0_0v (fun _ => activeSpan126) n4170_0_0t6
private theorem n4170_0_0j7 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t7
private theorem n4170_0_0j8 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t8
private theorem n4170_0_0j9 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4170_0_0v (by simp) n4170_0_0t9
private theorem n4170_0_0j4 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4170_valid endpointValue4171_valid endpointPass4170_4
private theorem n4170_0_0j10 : SpanFeatureComponent (atomOwner ⟨4170,by decide⟩) 126 (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4170_valid endpointValue4171_valid endpointPass4170_10
theorem atomReplay4170 : Numerics.SpanFeatureBounds (atomOwner ⟨4170,by decide⟩) (atomSpan ⟨4170,by decide⟩) (atomLeft ⟨4170,by decide⟩) (atomRight ⟨4170,by decide⟩) := by
  have hs : atomSpan ⟨4170,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4170,by decide⟩ = (⟨1064878173,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4170,by decide⟩ = (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4170_0_0j0
  · exact n4170_0_0j1
  · exact n4170_0_0j2
  · exact n4170_0_0j3
  · exact n4170_0_0j4
  · exact n4170_0_0j5
  · exact n4170_0_0j6
  · exact n4170_0_0j7
  · exact n4170_0_0j8
  · exact n4170_0_0j9
  · exact n4170_0_0j10
private theorem n4171_0_0j0 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t0
private theorem n4171_0_0j1 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t1
private theorem n4171_0_0j2 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t2
private theorem n4171_0_0j3 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t3
private theorem n4171_0_0j5 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t5
private theorem n4171_0_0j6 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4171_0_0v (fun _ => activeSpan126) n4171_0_0t6
private theorem n4171_0_0j7 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t7
private theorem n4171_0_0j8 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t8
private theorem n4171_0_0j9 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4171_0_0v (by simp) n4171_0_0t9
private theorem n4171_0_0j4 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4171_valid endpointValue4172_valid endpointPass4171_4
private theorem n4171_0_0j10 : SpanFeatureComponent (atomOwner ⟨4171,by decide⟩) 126 (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4171_valid endpointValue4172_valid endpointPass4171_10
theorem atomReplay4171 : Numerics.SpanFeatureBounds (atomOwner ⟨4171,by decide⟩) (atomSpan ⟨4171,by decide⟩) (atomLeft ⟨4171,by decide⟩) (atomRight ⟨4171,by decide⟩) := by
  have hs : atomSpan ⟨4171,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4171,by decide⟩ = (⟨3593991079,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4171,by decide⟩ = (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4171_0_0j0
  · exact n4171_0_0j1
  · exact n4171_0_0j2
  · exact n4171_0_0j3
  · exact n4171_0_0j4
  · exact n4171_0_0j5
  · exact n4171_0_0j6
  · exact n4171_0_0j7
  · exact n4171_0_0j8
  · exact n4171_0_0j9
  · exact n4171_0_0j10
private theorem n4172_0_0j0 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t0
private theorem n4172_0_0j1 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t1
private theorem n4172_0_0j2 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t2
private theorem n4172_0_0j3 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t3
private theorem n4172_0_0j5 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t5
private theorem n4172_0_0j6 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4172_0_0v (fun _ => activeSpan126) n4172_0_0t6
private theorem n4172_0_0j7 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t7
private theorem n4172_0_0j8 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t8
private theorem n4172_0_0j9 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4172_0_0v (by simp) n4172_0_0t9
private theorem n4172_0_0j4 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4172_valid endpointValue4173_valid endpointPass4172_4
private theorem n4172_0_0j10 : SpanFeatureComponent (atomOwner ⟨4172,by decide⟩) 126 (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) (⟨16639097,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4172_valid endpointValue4173_valid endpointPass4172_10
theorem atomReplay4172 : Numerics.SpanFeatureBounds (atomOwner ⟨4172,by decide⟩) (atomSpan ⟨4172,by decide⟩) (atomLeft ⟨4172,by decide⟩) (atomRight ⟨4172,by decide⟩) := by
  have hs : atomSpan ⟨4172,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4172,by decide⟩ = (⟨28752144949,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4172,by decide⟩ = (⟨16639097,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4172_0_0j0
  · exact n4172_0_0j1
  · exact n4172_0_0j2
  · exact n4172_0_0j3
  · exact n4172_0_0j4
  · exact n4172_0_0j5
  · exact n4172_0_0j6
  · exact n4172_0_0j7
  · exact n4172_0_0j8
  · exact n4172_0_0j9
  · exact n4172_0_0j10
private theorem n4173_0_0j0 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t0
private theorem n4173_0_0j1 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t1
private theorem n4173_0_0j2 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t2
private theorem n4173_0_0j3 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t3
private theorem n4173_0_0j5 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t5
private theorem n4173_0_0j6 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4173_0_0v (fun _ => activeSpan126) n4173_0_0t6
private theorem n4173_0_0j7 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t7
private theorem n4173_0_0j8 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t8
private theorem n4173_0_0j9 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4173_0_0v (by simp) n4173_0_0t9
private theorem n4173_0_0j4 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4173_valid endpointValue4174_valid endpointPass4173_4
private theorem n4173_0_0j10 : SpanFeatureComponent (atomOwner ⟨4173,by decide⟩) 126 (⟨16639097,26214400,by decide,by decide⟩ : ℚ) (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4173_valid endpointValue4174_valid endpointPass4173_10
theorem atomReplay4173 : Numerics.SpanFeatureBounds (atomOwner ⟨4173,by decide⟩) (atomSpan ⟨4173,by decide⟩) (atomLeft ⟨4173,by decide⟩) (atomRight ⟨4173,by decide⟩) := by
  have hs : atomSpan ⟨4173,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4173,by decide⟩ = (⟨16639097,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4173,by decide⟩ = (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4173_0_0j0
  · exact n4173_0_0j1
  · exact n4173_0_0j2
  · exact n4173_0_0j3
  · exact n4173_0_0j4
  · exact n4173_0_0j5
  · exact n4173_0_0j6
  · exact n4173_0_0j7
  · exact n4173_0_0j8
  · exact n4173_0_0j9
  · exact n4173_0_0j10
private theorem n4174_0_0j0 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t0
private theorem n4174_0_0j1 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t1
private theorem n4174_0_0j2 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t2
private theorem n4174_0_0j3 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t3
private theorem n4174_0_0j5 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t5
private theorem n4174_0_0j6 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4174_0_0v (fun _ => activeSpan126) n4174_0_0t6
private theorem n4174_0_0j7 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t7
private theorem n4174_0_0j8 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t8
private theorem n4174_0_0j9 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4174_0_0v (by simp) n4174_0_0t9
private theorem n4174_0_0j4 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4174_valid endpointValue4175_valid endpointPass4174_4
private theorem n4174_0_0j10 : SpanFeatureComponent (atomOwner ⟨4174,by decide⟩) 126 (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4174_valid endpointValue4175_valid endpointPass4174_10
theorem atomReplay4174 : Numerics.SpanFeatureBounds (atomOwner ⟨4174,by decide⟩) (atomSpan ⟨4174,by decide⟩) (atomLeft ⟨4174,by decide⟩) (atomRight ⟨4174,by decide⟩) := by
  have hs : atomSpan ⟨4174,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4174,by decide⟩ = (⟨28752572627,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4174,by decide⟩ = (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4174_0_0j0
  · exact n4174_0_0j1
  · exact n4174_0_0j2
  · exact n4174_0_0j3
  · exact n4174_0_0j4
  · exact n4174_0_0j5
  · exact n4174_0_0j6
  · exact n4174_0_0j7
  · exact n4174_0_0j8
  · exact n4174_0_0j9
  · exact n4174_0_0j10
private theorem n4175_0_0j0 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t0
private theorem n4175_0_0j1 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t1
private theorem n4175_0_0j2 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t2
private theorem n4175_0_0j3 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t3
private theorem n4175_0_0j5 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t5
private theorem n4175_0_0j6 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4175_0_0v (fun _ => activeSpan126) n4175_0_0t6
private theorem n4175_0_0j7 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t7
private theorem n4175_0_0j8 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t8
private theorem n4175_0_0j9 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4175_0_0v (by simp) n4175_0_0t9
private theorem n4175_0_0j4 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4175_valid endpointValue4176_valid endpointPass4175_4
private theorem n4175_0_0j10 : SpanFeatureComponent (atomOwner ⟨4175,by decide⟩) 126 (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4175_valid endpointValue4176_valid endpointPass4175_10
theorem atomReplay4175 : Numerics.SpanFeatureBounds (atomOwner ⟨4175,by decide⟩) (atomSpan ⟨4175,by decide⟩) (atomLeft ⟨4175,by decide⟩) (atomRight ⟨4175,by decide⟩) := by
  have hs : atomSpan ⟨4175,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4175,by decide⟩ = (⟨3594097997,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4175,by decide⟩ = (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4175_0_0j0
  · exact n4175_0_0j1
  · exact n4175_0_0j2
  · exact n4175_0_0j3
  · exact n4175_0_0j4
  · exact n4175_0_0j5
  · exact n4175_0_0j6
  · exact n4175_0_0j7
  · exact n4175_0_0j8
  · exact n4175_0_0j9
  · exact n4175_0_0j10
private theorem n4176_0_0j0 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t0
private theorem n4176_0_0j1 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t1
private theorem n4176_0_0j2 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t2
private theorem n4176_0_0j3 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t3
private theorem n4176_0_0j5 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t5
private theorem n4176_0_0j6 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4176_0_0v (fun _ => activeSpan126) n4176_0_0t6
private theorem n4176_0_0j7 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t7
private theorem n4176_0_0j8 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t8
private theorem n4176_0_0j9 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4176_0_0v (by simp) n4176_0_0t9
private theorem n4176_0_0j4 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4176_valid endpointValue4177_valid endpointPass4176_4
private theorem n4176_0_0j10 : SpanFeatureComponent (atomOwner ⟨4176,by decide⟩) 126 (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) (⟨56158597,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4176_valid endpointValue4177_valid endpointPass4176_10
theorem atomReplay4176 : Numerics.SpanFeatureBounds (atomOwner ⟨4176,by decide⟩) (atomSpan ⟨4176,by decide⟩) (atomLeft ⟨4176,by decide⟩) (atomRight ⟨4176,by decide⟩) := by
  have hs : atomSpan ⟨4176,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4176,by decide⟩ = (⟨1064925691,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4176,by decide⟩ = (⟨56158597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4176_0_0j0
  · exact n4176_0_0j1
  · exact n4176_0_0j2
  · exact n4176_0_0j3
  · exact n4176_0_0j4
  · exact n4176_0_0j5
  · exact n4176_0_0j6
  · exact n4176_0_0j7
  · exact n4176_0_0j8
  · exact n4176_0_0j9
  · exact n4176_0_0j10
private theorem n4177_0_0j0 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t0
private theorem n4177_0_0j1 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t1
private theorem n4177_0_0j2 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t2
private theorem n4177_0_0j3 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t3
private theorem n4177_0_0j5 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t5
private theorem n4177_0_0j6 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4177_0_0v (fun _ => activeSpan126) n4177_0_0t6
private theorem n4177_0_0j7 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t7
private theorem n4177_0_0j8 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t8
private theorem n4177_0_0j9 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4177_0_0v (by simp) n4177_0_0t9
private theorem n4177_0_0j4 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4177_valid endpointValue4178_valid endpointPass4177_4
private theorem n4177_0_0j10 : SpanFeatureComponent (atomOwner ⟨4177,by decide⟩) 126 (⟨56158597,88473600,by decide,by decide⟩ : ℚ) (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4177_valid endpointValue4178_valid endpointPass4177_10
theorem atomReplay4177 : Numerics.SpanFeatureBounds (atomOwner ⟨4177,by decide⟩) (atomSpan ⟨4177,by decide⟩) (atomLeft ⟨4177,by decide⟩) (atomRight ⟨4177,by decide⟩) := by
  have hs : atomSpan ⟨4177,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4177,by decide⟩ = (⟨56158597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4177,by decide⟩ = (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4177_0_0j0
  · exact n4177_0_0j1
  · exact n4177_0_0j2
  · exact n4177_0_0j3
  · exact n4177_0_0j4
  · exact n4177_0_0j5
  · exact n4177_0_0j6
  · exact n4177_0_0j7
  · exact n4177_0_0j8
  · exact n4177_0_0j9
  · exact n4177_0_0j10
private theorem n4178_0_0j0 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t0
private theorem n4178_0_0j1 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t1
private theorem n4178_0_0j2 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t2
private theorem n4178_0_0j3 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t3
private theorem n4178_0_0j5 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t5
private theorem n4178_0_0j6 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4178_0_0v (fun _ => activeSpan126) n4178_0_0t6
private theorem n4178_0_0j7 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t7
private theorem n4178_0_0j8 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t8
private theorem n4178_0_0j9 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4178_0_0v (by simp) n4178_0_0t9
private theorem n4178_0_0j4 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4178_valid endpointValue4179_valid endpointPass4178_4
private theorem n4178_0_0j10 : SpanFeatureComponent (atomOwner ⟨4178,by decide⟩) 126 (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) (⟨133118577,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4178_valid endpointValue4179_valid endpointPass4178_10
theorem atomReplay4178 : Numerics.SpanFeatureBounds (atomOwner ⟨4178,by decide⟩) (atomSpan ⟨4178,by decide⟩) (atomLeft ⟨4178,by decide⟩) (atomRight ⟨4178,by decide⟩) := by
  have hs : atomSpan ⟨4178,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4178,by decide⟩ = (⟨28753407991,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4178,by decide⟩ = (⟨133118577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4178_0_0j0
  · exact n4178_0_0j1
  · exact n4178_0_0j2
  · exact n4178_0_0j3
  · exact n4178_0_0j4
  · exact n4178_0_0j5
  · exact n4178_0_0j6
  · exact n4178_0_0j7
  · exact n4178_0_0j8
  · exact n4178_0_0j9
  · exact n4178_0_0j10
private theorem n4179_0_0j0 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t0
private theorem n4179_0_0j1 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t1
private theorem n4179_0_0j2 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t2
private theorem n4179_0_0j3 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t3
private theorem n4179_0_0j5 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t5
private theorem n4179_0_0j6 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4179_0_0v (fun _ => activeSpan126) n4179_0_0t6
private theorem n4179_0_0j7 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t7
private theorem n4179_0_0j8 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t8
private theorem n4179_0_0j9 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4179_0_0v (by simp) n4179_0_0t9
private theorem n4179_0_0j4 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4179_valid endpointValue4180_valid endpointPass4179_4
private theorem n4179_0_0j10 : SpanFeatureComponent (atomOwner ⟨4179,by decide⟩) 126 (⟨133118577,209715200,by decide,by decide⟩ : ℚ) (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4179_valid endpointValue4180_valid endpointPass4179_10
theorem atomReplay4179 : Numerics.SpanFeatureBounds (atomOwner ⟨4179,by decide⟩) (atomSpan ⟨4179,by decide⟩) (atomLeft ⟨4179,by decide⟩) (atomRight ⟨4179,by decide⟩) := by
  have hs : atomSpan ⟨4179,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4179,by decide⟩ = (⟨133118577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4179,by decide⟩ = (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4179_0_0j0
  · exact n4179_0_0j1
  · exact n4179_0_0j2
  · exact n4179_0_0j3
  · exact n4179_0_0j4
  · exact n4179_0_0j5
  · exact n4179_0_0j6
  · exact n4179_0_0j7
  · exact n4179_0_0j8
  · exact n4179_0_0j9
  · exact n4179_0_0j10
private theorem n4180_0_0j0 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t0
private theorem n4180_0_0j1 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t1
private theorem n4180_0_0j2 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t2
private theorem n4180_0_0j3 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t3
private theorem n4180_0_0j5 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t5
private theorem n4180_0_0j6 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4180_0_0v (fun _ => activeSpan126) n4180_0_0t6
private theorem n4180_0_0j7 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t7
private theorem n4180_0_0j8 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t8
private theorem n4180_0_0j9 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4180_0_0v (by simp) n4180_0_0t9
private theorem n4180_0_0j4 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4180_valid endpointValue4181_valid endpointPass4180_4
private theorem n4180_0_0j10 : SpanFeatureComponent (atomOwner ⟨4180,by decide⟩) 126 (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) (⟨449281513,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4180_valid endpointValue4181_valid endpointPass4180_10
theorem atomReplay4180 : Numerics.SpanFeatureBounds (atomOwner ⟨4180,by decide⟩) (atomSpan ⟨4180,by decide⟩) (atomLeft ⟨4180,by decide⟩) (atomRight ⟨4180,by decide⟩) := by
  have hs : atomSpan ⟨4180,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4180,by decide⟩ = (⟨28753815581,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4180,by decide⟩ = (⟨449281513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4180_0_0j0
  · exact n4180_0_0j1
  · exact n4180_0_0j2
  · exact n4180_0_0j3
  · exact n4180_0_0j4
  · exact n4180_0_0j5
  · exact n4180_0_0j6
  · exact n4180_0_0j7
  · exact n4180_0_0j8
  · exact n4180_0_0j9
  · exact n4180_0_0j10
private theorem n4181_0_0j0 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t0
private theorem n4181_0_0j1 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t1
private theorem n4181_0_0j2 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t2
private theorem n4181_0_0j3 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t3
private theorem n4181_0_0j5 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t5
private theorem n4181_0_0j6 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4181_0_0v (fun _ => activeSpan126) n4181_0_0t6
private theorem n4181_0_0j7 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t7
private theorem n4181_0_0j8 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t8
private theorem n4181_0_0j9 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4181_0_0v (by simp) n4181_0_0t9
private theorem n4181_0_0j4 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4181_valid endpointValue4182_valid endpointPass4181_4
private theorem n4181_0_0j10 : SpanFeatureComponent (atomOwner ⟨4181,by decide⟩) 126 (⟨449281513,707788800,by decide,by decide⟩ : ℚ) (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4181_valid endpointValue4182_valid endpointPass4181_10
theorem atomReplay4181 : Numerics.SpanFeatureBounds (atomOwner ⟨4181,by decide⟩) (atomSpan ⟨4181,by decide⟩) (atomLeft ⟨4181,by decide⟩) (atomRight ⟨4181,by decide⟩) := by
  have hs : atomSpan ⟨4181,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4181,by decide⟩ = (⟨449281513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4181,by decide⟩ = (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4181_0_0j0
  · exact n4181_0_0j1
  · exact n4181_0_0j2
  · exact n4181_0_0j3
  · exact n4181_0_0j4
  · exact n4181_0_0j5
  · exact n4181_0_0j6
  · exact n4181_0_0j7
  · exact n4181_0_0j8
  · exact n4181_0_0j9
  · exact n4181_0_0j10
private theorem n4182_0_0j0 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t0
private theorem n4182_0_0j1 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t1
private theorem n4182_0_0j2 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t2
private theorem n4182_0_0j3 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t3
private theorem n4182_0_0j5 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t5
private theorem n4182_0_0j6 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4182_0_0v (fun _ => activeSpan126) n4182_0_0t6
private theorem n4182_0_0j7 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t7
private theorem n4182_0_0j8 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t8
private theorem n4182_0_0j9 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4182_0_0v (by simp) n4182_0_0t9
private theorem n4182_0_0j4 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4182_valid endpointValue4183_valid endpointPass4182_4
private theorem n4182_0_0j10 : SpanFeatureComponent (atomOwner ⟨4182,by decide⟩) 126 (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4182_valid endpointValue4183_valid endpointPass4182_10
theorem atomReplay4182 : Numerics.SpanFeatureBounds (atomOwner ⟨4182,by decide⟩) (atomSpan ⟨4182,by decide⟩) (atomLeft ⟨4182,by decide⟩) (atomRight ⟨4182,by decide⟩) := by
  have hs : atomSpan ⟨4182,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4182,by decide⟩ = (⟨1064970977,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4182,by decide⟩ = (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4182_0_0j0
  · exact n4182_0_0j1
  · exact n4182_0_0j2
  · exact n4182_0_0j3
  · exact n4182_0_0j4
  · exact n4182_0_0j5
  · exact n4182_0_0j6
  · exact n4182_0_0j7
  · exact n4182_0_0j8
  · exact n4182_0_0j9
  · exact n4182_0_0j10
private theorem n4183_0_0j0 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t0
private theorem n4183_0_0j1 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t1
private theorem n4183_0_0j2 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t2
private theorem n4183_0_0j3 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t3
private theorem n4183_0_0j5 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t5
private theorem n4183_0_0j6 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4183_0_0v (fun _ => activeSpan126) n4183_0_0t6
private theorem n4183_0_0j7 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t7
private theorem n4183_0_0j8 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t8
private theorem n4183_0_0j9 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4183_0_0v (by simp) n4183_0_0t9
private theorem n4183_0_0j4 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4183_valid endpointValue4184_valid endpointPass4183_4
private theorem n4183_0_0j10 : SpanFeatureComponent (atomOwner ⟨4183,by decide⟩) 126 (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4183_valid endpointValue4184_valid endpointPass4183_10
theorem atomReplay4183 : Numerics.SpanFeatureBounds (atomOwner ⟨4183,by decide⟩) (atomSpan ⟨4183,by decide⟩) (atomLeft ⟨4183,by decide⟩) (atomRight ⟨4183,by decide⟩) := by
  have hs : atomSpan ⟨4183,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4183,by decide⟩ = (⟨3594301777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4183,by decide⟩ = (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4183_0_0j0
  · exact n4183_0_0j1
  · exact n4183_0_0j2
  · exact n4183_0_0j3
  · exact n4183_0_0j4
  · exact n4183_0_0j5
  · exact n4183_0_0j6
  · exact n4183_0_0j7
  · exact n4183_0_0j8
  · exact n4183_0_0j9
  · exact n4183_0_0j10
private theorem n4184_0_0j0 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t0
private theorem n4184_0_0j1 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t1
private theorem n4184_0_0j2 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t2
private theorem n4184_0_0j3 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t3
private theorem n4184_0_0j5 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t5
private theorem n4184_0_0j6 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4184_0_0v (fun _ => activeSpan126) n4184_0_0t6
private theorem n4184_0_0j7 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t7
private theorem n4184_0_0j8 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t8
private theorem n4184_0_0j9 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4184_0_0v (by simp) n4184_0_0t9
private theorem n4184_0_0j4 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4184_valid endpointValue4185_valid endpointPass4184_4
private theorem n4184_0_0j10 : SpanFeatureComponent (atomOwner ⟨4184,by decide⟩) 126 (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) (⟨32501,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4184_valid endpointValue4185_valid endpointPass4184_10
theorem atomReplay4184 : Numerics.SpanFeatureBounds (atomOwner ⟨4184,by decide⟩) (atomSpan ⟨4184,by decide⟩) (atomLeft ⟨4184,by decide⟩) (atomRight ⟨4184,by decide⟩) := by
  have hs : atomSpan ⟨4184,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4184,by decide⟩ = (⟨28754610337,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4184,by decide⟩ = (⟨32501,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4184_0_0j0
  · exact n4184_0_0j1
  · exact n4184_0_0j2
  · exact n4184_0_0j3
  · exact n4184_0_0j4
  · exact n4184_0_0j5
  · exact n4184_0_0j6
  · exact n4184_0_0j7
  · exact n4184_0_0j8
  · exact n4184_0_0j9
  · exact n4184_0_0j10
private theorem n4185_0_0j0 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t0
private theorem n4185_0_0j1 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t1
private theorem n4185_0_0j2 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t2
private theorem n4185_0_0j3 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t3
private theorem n4185_0_0j5 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t5
private theorem n4185_0_0j6 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4185_0_0v (fun _ => activeSpan126) n4185_0_0t6
private theorem n4185_0_0j7 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t7
private theorem n4185_0_0j8 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t8
private theorem n4185_0_0j9 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4185_0_0v (by simp) n4185_0_0t9
private theorem n4185_0_0j4 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4185_valid endpointValue4186_valid endpointPass4185_4
private theorem n4185_0_0j10 : SpanFeatureComponent (atomOwner ⟨4185,by decide⟩) 126 (⟨32501,51200,by decide,by decide⟩ : ℚ) (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4185_valid endpointValue4186_valid endpointPass4185_10
theorem atomReplay4185 : Numerics.SpanFeatureBounds (atomOwner ⟨4185,by decide⟩) (atomSpan ⟨4185,by decide⟩) (atomLeft ⟨4185,by decide⟩) (atomRight ⟨4185,by decide⟩) := by
  have hs : atomSpan ⟨4185,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4185,by decide⟩ = (⟨32501,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4185,by decide⟩ = (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4185_0_0j0
  · exact n4185_0_0j1
  · exact n4185_0_0j2
  · exact n4185_0_0j3
  · exact n4185_0_0j4
  · exact n4185_0_0j5
  · exact n4185_0_0j6
  · exact n4185_0_0j7
  · exact n4185_0_0j8
  · exact n4185_0_0j9
  · exact n4185_0_0j10
private theorem n4186_0_0j0 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t0
private theorem n4186_0_0j1 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t1
private theorem n4186_0_0j2 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t2
private theorem n4186_0_0j3 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t3
private theorem n4186_0_0j5 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t5
private theorem n4186_0_0j6 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4186_0_0v (fun _ => activeSpan126) n4186_0_0t6
private theorem n4186_0_0j7 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t7
private theorem n4186_0_0j8 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t8
private theorem n4186_0_0j9 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4186_0_0v (by simp) n4186_0_0t9
private theorem n4186_0_0j4 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4186_valid endpointValue4187_valid endpointPass4186_4
private theorem n4186_0_0j10 : SpanFeatureComponent (atomOwner ⟨4186,by decide⟩) 126 (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4186_valid endpointValue4187_valid endpointPass4186_10
theorem atomReplay4186 : Numerics.SpanFeatureBounds (atomOwner ⟨4186,by decide⟩) (atomSpan ⟨4186,by decide⟩) (atomLeft ⟨4186,by decide⟩) (atomRight ⟨4186,by decide⟩) := by
  have hs : atomSpan ⟨4186,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4186,by decide⟩ = (⟨28754997407,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4186,by decide⟩ = (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4186_0_0j0
  · exact n4186_0_0j1
  · exact n4186_0_0j2
  · exact n4186_0_0j3
  · exact n4186_0_0j4
  · exact n4186_0_0j5
  · exact n4186_0_0j6
  · exact n4186_0_0j7
  · exact n4186_0_0j8
  · exact n4186_0_0j9
  · exact n4186_0_0j10
private theorem n4187_0_0j0 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t0
private theorem n4187_0_0j1 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t1
private theorem n4187_0_0j2 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t2
private theorem n4187_0_0j3 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t3
private theorem n4187_0_0j5 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t5
private theorem n4187_0_0j6 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4187_0_0v (fun _ => activeSpan126) n4187_0_0t6
private theorem n4187_0_0j7 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t7
private theorem n4187_0_0j8 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t8
private theorem n4187_0_0j9 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4187_0_0v (by simp) n4187_0_0t9
private theorem n4187_0_0j4 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4187_valid endpointValue4188_valid endpointPass4187_4
private theorem n4187_0_0j10 : SpanFeatureComponent (atomOwner ⟨4187,by decide⟩) 126 (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4187_valid endpointValue4188_valid endpointPass4187_10
theorem atomReplay4187 : Numerics.SpanFeatureBounds (atomOwner ⟨4187,by decide⟩) (atomSpan ⟨4187,by decide⟩) (atomLeft ⟨4187,by decide⟩) (atomRight ⟨4187,by decide⟩) := by
  have hs : atomSpan ⟨4187,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4187,by decide⟩ = (⟨3594398543,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4187,by decide⟩ = (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4187_0_0j0
  · exact n4187_0_0j1
  · exact n4187_0_0j2
  · exact n4187_0_0j3
  · exact n4187_0_0j4
  · exact n4187_0_0j5
  · exact n4187_0_0j6
  · exact n4187_0_0j7
  · exact n4187_0_0j8
  · exact n4187_0_0j9
  · exact n4187_0_0j10
private theorem n4188_0_0j0 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t0
private theorem n4188_0_0j1 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t1
private theorem n4188_0_0j2 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t2
private theorem n4188_0_0j3 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t3
private theorem n4188_0_0j5 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t5
private theorem n4188_0_0j6 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4188_0_0v (fun _ => activeSpan126) n4188_0_0t6
private theorem n4188_0_0j7 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t7
private theorem n4188_0_0j8 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t8
private theorem n4188_0_0j9 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4188_0_0v (by simp) n4188_0_0t9
private theorem n4188_0_0j4 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4188_valid endpointValue4189_valid endpointPass4188_4
private theorem n4188_0_0j10 : SpanFeatureComponent (atomOwner ⟨4188,by decide⟩) 126 (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) (⟨449305703,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4188_valid endpointValue4189_valid endpointPass4188_10
theorem atomReplay4188 : Numerics.SpanFeatureBounds (atomOwner ⟨4188,by decide⟩) (atomSpan ⟨4188,by decide⟩) (atomLeft ⟨4188,by decide⟩) (atomRight ⟨4188,by decide⟩) := by
  have hs : atomSpan ⟨4188,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4188,by decide⟩ = (⟨1065013983,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4188,by decide⟩ = (⟨449305703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4188_0_0j0
  · exact n4188_0_0j1
  · exact n4188_0_0j2
  · exact n4188_0_0j3
  · exact n4188_0_0j4
  · exact n4188_0_0j5
  · exact n4188_0_0j6
  · exact n4188_0_0j7
  · exact n4188_0_0j8
  · exact n4188_0_0j9
  · exact n4188_0_0j10
private theorem n4189_0_0j0 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t0
private theorem n4189_0_0j1 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t1
private theorem n4189_0_0j2 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t2
private theorem n4189_0_0j3 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t3
private theorem n4189_0_0j5 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t5
private theorem n4189_0_0j6 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4189_0_0v (fun _ => activeSpan126) n4189_0_0t6
private theorem n4189_0_0j7 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t7
private theorem n4189_0_0j8 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t8
private theorem n4189_0_0j9 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4189_0_0v (by simp) n4189_0_0t9
private theorem n4189_0_0j4 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4189_valid endpointValue4190_valid endpointPass4189_4
private theorem n4189_0_0j10 : SpanFeatureComponent (atomOwner ⟨4189,by decide⟩) 126 (⟨449305703,707788800,by decide,by decide⟩ : ℚ) (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4189_valid endpointValue4190_valid endpointPass4189_10
theorem atomReplay4189 : Numerics.SpanFeatureBounds (atomOwner ⟨4189,by decide⟩) (atomSpan ⟨4189,by decide⟩) (atomLeft ⟨4189,by decide⟩) (atomRight ⟨4189,by decide⟩) := by
  have hs : atomSpan ⟨4189,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4189,by decide⟩ = (⟨449305703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4189,by decide⟩ = (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4189_0_0j0
  · exact n4189_0_0j1
  · exact n4189_0_0j2
  · exact n4189_0_0j3
  · exact n4189_0_0j4
  · exact n4189_0_0j5
  · exact n4189_0_0j6
  · exact n4189_0_0j7
  · exact n4189_0_0j8
  · exact n4189_0_0j9
  · exact n4189_0_0j10
private theorem n4190_0_0j0 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t0
private theorem n4190_0_0j1 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t1
private theorem n4190_0_0j2 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t2
private theorem n4190_0_0j3 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t3
private theorem n4190_0_0j5 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t5
private theorem n4190_0_0j6 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4190_0_0v (fun _ => activeSpan126) n4190_0_0t6
private theorem n4190_0_0j7 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t7
private theorem n4190_0_0j8 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t8
private theorem n4190_0_0j9 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4190_0_0v (by simp) n4190_0_0t9
private theorem n4190_0_0j4 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4190_valid endpointValue4191_valid endpointPass4190_4
private theorem n4190_0_0j10 : SpanFeatureComponent (atomOwner ⟨4190,by decide⟩) 126 (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) (⟨133129327,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4190_valid endpointValue4191_valid endpointPass4190_10
theorem atomReplay4190 : Numerics.SpanFeatureBounds (atomOwner ⟨4190,by decide⟩) (atomSpan ⟨4190,by decide⟩) (atomLeft ⟨4190,by decide⟩) (atomRight ⟨4190,by decide⟩) := by
  have hs : atomSpan ⟨4190,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4190,by decide⟩ = (⟨28755750691,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4190,by decide⟩ = (⟨133129327,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4190_0_0j0
  · exact n4190_0_0j1
  · exact n4190_0_0j2
  · exact n4190_0_0j3
  · exact n4190_0_0j4
  · exact n4190_0_0j5
  · exact n4190_0_0j6
  · exact n4190_0_0j7
  · exact n4190_0_0j8
  · exact n4190_0_0j9
  · exact n4190_0_0j10
private theorem n4191_0_0j0 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t0
private theorem n4191_0_0j1 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t1
private theorem n4191_0_0j2 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t2
private theorem n4191_0_0j3 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t3
private theorem n4191_0_0j5 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t5
private theorem n4191_0_0j6 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes126) n4191_0_0v (fun _ => activeSpan126) n4191_0_0t6
private theorem n4191_0_0j7 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t7
private theorem n4191_0_0j8 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t8
private theorem n4191_0_0j9 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4191_0_0v (by simp) n4191_0_0t9
private theorem n4191_0_0j4 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion133.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4191_valid endpointValue4192_valid endpointPass4191_4
private theorem n4191_0_0j10 : SpanFeatureComponent (atomOwner ⟨4191,by decide⟩) 126 (⟨133129327,209715200,by decide,by decide⟩ : ℚ) (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion381.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4191_valid endpointValue4192_valid endpointPass4191_10
theorem atomReplay4191 : Numerics.SpanFeatureBounds (atomOwner ⟨4191,by decide⟩) (atomSpan ⟨4191,by decide⟩) (atomLeft ⟨4191,by decide⟩) (atomRight ⟨4191,by decide⟩) := by
  have hs : atomSpan ⟨4191,by decide⟩ = 126 := by decide +kernel
  have hl : atomLeft ⟨4191,by decide⟩ = (⟨133129327,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4191,by decide⟩ = (⟨28756116809,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4191_0_0j0
  · exact n4191_0_0j1
  · exact n4191_0_0j2
  · exact n4191_0_0j3
  · exact n4191_0_0j4
  · exact n4191_0_0j5
  · exact n4191_0_0j6
  · exact n4191_0_0j7
  · exact n4191_0_0j8
  · exact n4191_0_0j9
  · exact n4191_0_0j10

theorem replayPart130 : CoversIndices AtomReplayed 4160 4192 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4160 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4160
  · intro h
    exact atomReplay4161
  · intro h
    exact atomReplay4162
  · intro h
    exact atomReplay4163
  · intro h
    exact atomReplay4164
  · intro h
    exact atomReplay4165
  · intro h
    exact atomReplay4166
  · intro h
    exact atomReplay4167
  · intro h
    exact atomReplay4168
  · intro h
    exact atomReplay4169
  · intro h
    exact atomReplay4170
  · intro h
    exact atomReplay4171
  · intro h
    exact atomReplay4172
  · intro h
    exact atomReplay4173
  · intro h
    exact atomReplay4174
  · intro h
    exact atomReplay4175
  · intro h
    exact atomReplay4176
  · intro h
    exact atomReplay4177
  · intro h
    exact atomReplay4178
  · intro h
    exact atomReplay4179
  · intro h
    exact atomReplay4180
  · intro h
    exact atomReplay4181
  · intro h
    exact atomReplay4182
  · intro h
    exact atomReplay4183
  · intro h
    exact atomReplay4184
  · intro h
    exact atomReplay4185
  · intro h
    exact atomReplay4186
  · intro h
    exact atomReplay4187
  · intro h
    exact atomReplay4188
  · intro h
    exact atomReplay4189
  · intro h
    exact atomReplay4190
  · intro h
    exact atomReplay4191
end Frankl.CertificateFeature
