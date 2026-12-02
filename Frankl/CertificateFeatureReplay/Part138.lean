import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part138
import Frankl.CertificateFeatureReplay.Part136
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4416_0_0j0 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t0
private theorem n4416_0_0j1 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t1
private theorem n4416_0_0j2 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t2
private theorem n4416_0_0j3 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t3
private theorem n4416_0_0j5 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t5
private theorem n4416_0_0j6 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4416_0_0v (fun _ => activeSpan127) n4416_0_0t6
private theorem n4416_0_0j7 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t7
private theorem n4416_0_0j8 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t8
private theorem n4416_0_0j9 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4416_0_0v (by simp) n4416_0_0t9
private theorem n4416_0_0j4 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4416_valid endpointValue4417_valid endpointPass4416_4
private theorem n4416_0_0j10 : SpanFeatureComponent (atomOwner ⟨4416,by decide⟩) 127 (⟨133381347,209715200,by decide,by decide⟩ : ℚ) (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4416_valid endpointValue4417_valid endpointPass4416_10
theorem atomReplay4416 : Numerics.SpanFeatureBounds (atomOwner ⟨4416,by decide⟩) (atomSpan ⟨4416,by decide⟩) (atomLeft ⟨4416,by decide⟩) (atomRight ⟨4416,by decide⟩) := by
  have hs : atomSpan ⟨4416,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4416,by decide⟩ = (⟨133381347,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4416,by decide⟩ = (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4416_0_0j0
  · exact n4416_0_0j1
  · exact n4416_0_0j2
  · exact n4416_0_0j3
  · exact n4416_0_0j4
  · exact n4416_0_0j5
  · exact n4416_0_0j6
  · exact n4416_0_0j7
  · exact n4416_0_0j8
  · exact n4416_0_0j9
  · exact n4416_0_0j10
private theorem n4417_0_0j0 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t0
private theorem n4417_0_0j1 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t1
private theorem n4417_0_0j2 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t2
private theorem n4417_0_0j3 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t3
private theorem n4417_0_0j5 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t5
private theorem n4417_0_0j6 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4417_0_0v (fun _ => activeSpan127) n4417_0_0t6
private theorem n4417_0_0j7 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t7
private theorem n4417_0_0j8 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t8
private theorem n4417_0_0j9 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4417_0_0v (by simp) n4417_0_0t9
private theorem n4417_0_0j4 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4417_valid endpointValue4418_valid endpointPass4417_4
private theorem n4417_0_0j10 : SpanFeatureComponent (atomOwner ⟨4417,by decide⟩) 127 (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) (⟨175849,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4417_valid endpointValue4418_valid endpointPass4417_10
theorem atomReplay4417 : Numerics.SpanFeatureBounds (atomOwner ⟨4417,by decide⟩) (atomSpan ⟨4417,by decide⟩) (atomLeft ⟨4417,by decide⟩) (atomRight ⟨4417,by decide⟩) := by
  have hs : atomSpan ⟨4417,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4417,by decide⟩ = (⟨28810735073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4417,by decide⟩ = (⟨175849,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4417_0_0j0
  · exact n4417_0_0j1
  · exact n4417_0_0j2
  · exact n4417_0_0j3
  · exact n4417_0_0j4
  · exact n4417_0_0j5
  · exact n4417_0_0j6
  · exact n4417_0_0j7
  · exact n4417_0_0j8
  · exact n4417_0_0j9
  · exact n4417_0_0j10
private theorem n4418_0_0j0 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t0
private theorem n4418_0_0j1 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t1
private theorem n4418_0_0j2 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t2
private theorem n4418_0_0j3 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t3
private theorem n4418_0_0j5 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t5
private theorem n4418_0_0j6 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4418_0_0v (fun _ => activeSpan127) n4418_0_0t6
private theorem n4418_0_0j7 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t7
private theorem n4418_0_0j8 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t8
private theorem n4418_0_0j9 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4418_0_0v (by simp) n4418_0_0t9
private theorem n4418_0_0j4 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4418_valid endpointValue4419_valid endpointPass4418_4
private theorem n4418_0_0j10 : SpanFeatureComponent (atomOwner ⟨4418,by decide⟩) 127 (⟨175849,276480,by decide,by decide⟩ : ℚ) (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4418_valid endpointValue4419_valid endpointPass4418_10
theorem atomReplay4418 : Numerics.SpanFeatureBounds (atomOwner ⟨4418,by decide⟩) (atomSpan ⟨4418,by decide⟩) (atomLeft ⟨4418,by decide⟩) (atomRight ⟨4418,by decide⟩) := by
  have hs : atomSpan ⟨4418,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4418,by decide⟩ = (⟨175849,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4418,by decide⟩ = (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4418_0_0j0
  · exact n4418_0_0j1
  · exact n4418_0_0j2
  · exact n4418_0_0j3
  · exact n4418_0_0j4
  · exact n4418_0_0j5
  · exact n4418_0_0j6
  · exact n4418_0_0j7
  · exact n4418_0_0j8
  · exact n4418_0_0j9
  · exact n4418_0_0j10
private theorem n4419_0_0j0 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t0
private theorem n4419_0_0j1 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t1
private theorem n4419_0_0j2 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t2
private theorem n4419_0_0j3 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t3
private theorem n4419_0_0j5 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t5
private theorem n4419_0_0j6 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4419_0_0v (fun _ => activeSpan127) n4419_0_0t6
private theorem n4419_0_0j7 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t7
private theorem n4419_0_0j8 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t8
private theorem n4419_0_0j9 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4419_0_0v (by simp) n4419_0_0t9
private theorem n4419_0_0j4 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4419_valid endpointValue4420_valid endpointPass4419_4
private theorem n4419_0_0j10 : SpanFeatureComponent (atomOwner ⟨4419,by decide⟩) 127 (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4419_valid endpointValue4420_valid endpointPass4419_10
theorem atomReplay4419 : Numerics.SpanFeatureBounds (atomOwner ⟨4419,by decide⟩) (atomSpan ⟨4419,by decide⟩) (atomLeft ⟨4419,by decide⟩) (atomRight ⟨4419,by decide⟩) := by
  have hs : atomSpan ⟨4419,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4419,by decide⟩ = (⟨1067091341,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4419,by decide⟩ = (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4419_0_0j0
  · exact n4419_0_0j1
  · exact n4419_0_0j2
  · exact n4419_0_0j3
  · exact n4419_0_0j4
  · exact n4419_0_0j5
  · exact n4419_0_0j6
  · exact n4419_0_0j7
  · exact n4419_0_0j8
  · exact n4419_0_0j9
  · exact n4419_0_0j10
private theorem n4420_0_0j0 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t0
private theorem n4420_0_0j1 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t1
private theorem n4420_0_0j2 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t2
private theorem n4420_0_0j3 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t3
private theorem n4420_0_0j5 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t5
private theorem n4420_0_0j6 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4420_0_0v (fun _ => activeSpan127) n4420_0_0t6
private theorem n4420_0_0j7 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t7
private theorem n4420_0_0j8 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t8
private theorem n4420_0_0j9 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4420_0_0v (by simp) n4420_0_0t9
private theorem n4420_0_0j4 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4420_valid endpointValue4421_valid endpointPass4420_4
private theorem n4420_0_0j10 : SpanFeatureComponent (atomOwner ⟨4420,by decide⟩) 127 (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4420_valid endpointValue4421_valid endpointPass4420_10
theorem atomReplay4420 : Numerics.SpanFeatureBounds (atomOwner ⟨4420,by decide⟩) (atomSpan ⟨4420,by decide⟩) (atomLeft ⟨4420,by decide⟩) (atomRight ⟨4420,by decide⟩) := by
  have hs : atomSpan ⟨4420,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4420,by decide⟩ = (⟨3601479151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4420,by decide⟩ = (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4420_0_0j0
  · exact n4420_0_0j1
  · exact n4420_0_0j2
  · exact n4420_0_0j3
  · exact n4420_0_0j4
  · exact n4420_0_0j5
  · exact n4420_0_0j6
  · exact n4420_0_0j7
  · exact n4420_0_0j8
  · exact n4420_0_0j9
  · exact n4420_0_0j10
private theorem n4421_0_0j0 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t0
private theorem n4421_0_0j1 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t1
private theorem n4421_0_0j2 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t2
private theorem n4421_0_0j3 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t3
private theorem n4421_0_0j5 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t5
private theorem n4421_0_0j6 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4421_0_0v (fun _ => activeSpan127) n4421_0_0t6
private theorem n4421_0_0j7 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t7
private theorem n4421_0_0j8 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t8
private theorem n4421_0_0j9 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4421_0_0v (by simp) n4421_0_0t9
private theorem n4421_0_0j4 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4421_valid endpointValue4422_valid endpointPass4421_4
private theorem n4421_0_0j10 : SpanFeatureComponent (atomOwner ⟨4421,by decide⟩) 127 (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) (⟨16673941,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4421_valid endpointValue4422_valid endpointPass4421_10
theorem atomReplay4421 : Numerics.SpanFeatureBounds (atomOwner ⟨4421,by decide⟩) (atomSpan ⟨4421,by decide⟩) (atomLeft ⟨4421,by decide⟩) (atomRight ⟨4421,by decide⟩) := by
  have hs : atomSpan ⟨4421,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4421,by decide⟩ = (⟨28812201157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4421,by decide⟩ = (⟨16673941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4421_0_0j0
  · exact n4421_0_0j1
  · exact n4421_0_0j2
  · exact n4421_0_0j3
  · exact n4421_0_0j4
  · exact n4421_0_0j5
  · exact n4421_0_0j6
  · exact n4421_0_0j7
  · exact n4421_0_0j8
  · exact n4421_0_0j9
  · exact n4421_0_0j10
private theorem n4422_0_0j0 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t0
private theorem n4422_0_0j1 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t1
private theorem n4422_0_0j2 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t2
private theorem n4422_0_0j3 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t3
private theorem n4422_0_0j5 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t5
private theorem n4422_0_0j6 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4422_0_0v (fun _ => activeSpan127) n4422_0_0t6
private theorem n4422_0_0j7 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t7
private theorem n4422_0_0j8 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t8
private theorem n4422_0_0j9 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4422_0_0v (by simp) n4422_0_0t9
private theorem n4422_0_0j4 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4422_valid endpointValue4423_valid endpointPass4422_4
private theorem n4422_0_0j10 : SpanFeatureComponent (atomOwner ⟨4422,by decide⟩) 127 (⟨16673941,26214400,by decide,by decide⟩ : ℚ) (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4422_valid endpointValue4423_valid endpointPass4422_10
theorem atomReplay4422 : Numerics.SpanFeatureBounds (atomOwner ⟨4422,by decide⟩) (atomSpan ⟨4422,by decide⟩) (atomLeft ⟨4422,by decide⟩) (atomRight ⟨4422,by decide⟩) := by
  have hs : atomSpan ⟨4422,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4422,by decide⟩ = (⟨16673941,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4422,by decide⟩ = (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4422_0_0j0
  · exact n4422_0_0j1
  · exact n4422_0_0j2
  · exact n4422_0_0j3
  · exact n4422_0_0j4
  · exact n4422_0_0j5
  · exact n4422_0_0j6
  · exact n4422_0_0j7
  · exact n4422_0_0j8
  · exact n4422_0_0j9
  · exact n4422_0_0j10
private theorem n4423_0_0j0 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t0
private theorem n4423_0_0j1 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t1
private theorem n4423_0_0j2 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t2
private theorem n4423_0_0j3 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t3
private theorem n4423_0_0j5 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t5
private theorem n4423_0_0j6 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4423_0_0v (fun _ => activeSpan127) n4423_0_0t6
private theorem n4423_0_0j7 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t7
private theorem n4423_0_0j8 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t8
private theorem n4423_0_0j9 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4423_0_0v (by simp) n4423_0_0t9
private theorem n4423_0_0j4 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4423_valid endpointValue4424_valid endpointPass4423_4
private theorem n4423_0_0j10 : SpanFeatureComponent (atomOwner ⟨4423,by decide⟩) 127 (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4423_valid endpointValue4424_valid endpointPass4423_10
theorem atomReplay4423 : Numerics.SpanFeatureBounds (atomOwner ⟨4423,by decide⟩) (atomSpan ⟨4423,by decide⟩) (atomLeft ⟨4423,by decide⟩) (atomRight ⟨4423,by decide⟩) := by
  have hs : atomSpan ⟨4423,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4423,by decide⟩ = (⟨1152517595,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4423,by decide⟩ = (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4423_0_0j0
  · exact n4423_0_0j1
  · exact n4423_0_0j2
  · exact n4423_0_0j3
  · exact n4423_0_0j4
  · exact n4423_0_0j5
  · exact n4423_0_0j6
  · exact n4423_0_0j7
  · exact n4423_0_0j8
  · exact n4423_0_0j9
  · exact n4423_0_0j10
private theorem n4424_0_0j0 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t0
private theorem n4424_0_0j1 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t1
private theorem n4424_0_0j2 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t2
private theorem n4424_0_0j3 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t3
private theorem n4424_0_0j5 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t5
private theorem n4424_0_0j6 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4424_0_0v (fun _ => activeSpan127) n4424_0_0t6
private theorem n4424_0_0j7 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t7
private theorem n4424_0_0j8 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t8
private theorem n4424_0_0j9 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4424_0_0v (by simp) n4424_0_0t9
private theorem n4424_0_0j4 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4424_valid endpointValue4425_valid endpointPass4424_4
private theorem n4424_0_0j10 : SpanFeatureComponent (atomOwner ⟨4424,by decide⟩) 127 (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4424_valid endpointValue4425_valid endpointPass4424_10
theorem atomReplay4424 : Numerics.SpanFeatureBounds (atomOwner ⟨4424,by decide⟩) (atomSpan ⟨4424,by decide⟩) (atomLeft ⟨4424,by decide⟩) (atomRight ⟨4424,by decide⟩) := by
  have hs : atomSpan ⟨4424,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4424,by decide⟩ = (⟨3601663829,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4424,by decide⟩ = (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4424_0_0j0
  · exact n4424_0_0j1
  · exact n4424_0_0j2
  · exact n4424_0_0j3
  · exact n4424_0_0j4
  · exact n4424_0_0j5
  · exact n4424_0_0j6
  · exact n4424_0_0j7
  · exact n4424_0_0j8
  · exact n4424_0_0j9
  · exact n4424_0_0j10
private theorem n4425_0_0j0 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t0
private theorem n4425_0_0j1 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t1
private theorem n4425_0_0j2 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t2
private theorem n4425_0_0j3 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t3
private theorem n4425_0_0j5 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t5
private theorem n4425_0_0j6 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4425_0_0v (fun _ => activeSpan127) n4425_0_0t6
private theorem n4425_0_0j7 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t7
private theorem n4425_0_0j8 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t8
private theorem n4425_0_0j9 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4425_0_0v (by simp) n4425_0_0t9
private theorem n4425_0_0j4 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4425_valid endpointValue4426_valid endpointPass4425_4
private theorem n4425_0_0j10 : SpanFeatureComponent (atomOwner ⟨4425,by decide⟩) 127 (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) (⟨56277451,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4425_valid endpointValue4426_valid endpointPass4425_10
theorem atomReplay4425 : Numerics.SpanFeatureBounds (atomOwner ⟨4425,by decide⟩) (atomSpan ⟨4425,by decide⟩) (atomLeft ⟨4425,by decide⟩) (atomRight ⟨4425,by decide⟩) := by
  have hs : atomSpan ⟨4425,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4425,by decide⟩ = (⟨1067173419,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4425,by decide⟩ = (⟨56277451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4425_0_0j0
  · exact n4425_0_0j1
  · exact n4425_0_0j2
  · exact n4425_0_0j3
  · exact n4425_0_0j4
  · exact n4425_0_0j5
  · exact n4425_0_0j6
  · exact n4425_0_0j7
  · exact n4425_0_0j8
  · exact n4425_0_0j9
  · exact n4425_0_0j10
private theorem n4426_0_0j0 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t0
private theorem n4426_0_0j1 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t1
private theorem n4426_0_0j2 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t2
private theorem n4426_0_0j3 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t3
private theorem n4426_0_0j5 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t5
private theorem n4426_0_0j6 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4426_0_0v (fun _ => activeSpan127) n4426_0_0t6
private theorem n4426_0_0j7 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t7
private theorem n4426_0_0j8 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t8
private theorem n4426_0_0j9 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4426_0_0v (by simp) n4426_0_0t9
private theorem n4426_0_0j4 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4426_valid endpointValue4427_valid endpointPass4426_4
private theorem n4426_0_0j10 : SpanFeatureComponent (atomOwner ⟨4426,by decide⟩) 127 (⟨56277451,88473600,by decide,by decide⟩ : ℚ) (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4426_valid endpointValue4427_valid endpointPass4426_10
theorem atomReplay4426 : Numerics.SpanFeatureBounds (atomOwner ⟨4426,by decide⟩) (atomSpan ⟨4426,by decide⟩) (atomLeft ⟨4426,by decide⟩) (atomRight ⟨4426,by decide⟩) := by
  have hs : atomSpan ⟨4426,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4426,by decide⟩ = (⟨56277451,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4426,by decide⟩ = (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4426_0_0j0
  · exact n4426_0_0j1
  · exact n4426_0_0j2
  · exact n4426_0_0j3
  · exact n4426_0_0j4
  · exact n4426_0_0j5
  · exact n4426_0_0j6
  · exact n4426_0_0j7
  · exact n4426_0_0j8
  · exact n4426_0_0j9
  · exact n4426_0_0j10
private theorem n4427_0_0j0 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t0
private theorem n4427_0_0j1 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t1
private theorem n4427_0_0j2 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t2
private theorem n4427_0_0j3 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t3
private theorem n4427_0_0j5 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t5
private theorem n4427_0_0j6 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4427_0_0v (fun _ => activeSpan127) n4427_0_0t6
private theorem n4427_0_0j7 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t7
private theorem n4427_0_0j8 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t8
private theorem n4427_0_0j9 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4427_0_0v (by simp) n4427_0_0t9
private theorem n4427_0_0j4 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4427_valid endpointValue4428_valid endpointPass4427_4
private theorem n4427_0_0j10 : SpanFeatureComponent (atomOwner ⟨4427,by decide⟩) 127 (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) (⟨26680373,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4427_valid endpointValue4428_valid endpointPass4427_10
theorem atomReplay4427 : Numerics.SpanFeatureBounds (atomOwner ⟨4427,by decide⟩) (atomSpan ⟨4427,by decide⟩) (atomLeft ⟨4427,by decide⟩) (atomRight ⟨4427,by decide⟩) := by
  have hs : atomSpan ⟨4427,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4427,by decide⟩ = (⟨28814428423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4427,by decide⟩ = (⟨26680373,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4427_0_0j0
  · exact n4427_0_0j1
  · exact n4427_0_0j2
  · exact n4427_0_0j3
  · exact n4427_0_0j4
  · exact n4427_0_0j5
  · exact n4427_0_0j6
  · exact n4427_0_0j7
  · exact n4427_0_0j8
  · exact n4427_0_0j9
  · exact n4427_0_0j10
private theorem n4428_0_0j0 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t0
private theorem n4428_0_0j1 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t1
private theorem n4428_0_0j2 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t2
private theorem n4428_0_0j3 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t3
private theorem n4428_0_0j5 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t5
private theorem n4428_0_0j6 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4428_0_0v (fun _ => activeSpan127) n4428_0_0t6
private theorem n4428_0_0j7 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t7
private theorem n4428_0_0j8 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t8
private theorem n4428_0_0j9 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4428_0_0v (by simp) n4428_0_0t9
private theorem n4428_0_0j4 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4428_valid endpointValue4429_valid endpointPass4428_4
private theorem n4428_0_0j10 : SpanFeatureComponent (atomOwner ⟨4428,by decide⟩) 127 (⟨26680373,41943040,by decide,by decide⟩ : ℚ) (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4428_valid endpointValue4429_valid endpointPass4428_10
theorem atomReplay4428 : Numerics.SpanFeatureBounds (atomOwner ⟨4428,by decide⟩) (atomSpan ⟨4428,by decide⟩) (atomLeft ⟨4428,by decide⟩) (atomRight ⟨4428,by decide⟩) := by
  have hs : atomSpan ⟨4428,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4428,by decide⟩ = (⟨26680373,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4428,by decide⟩ = (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4428_0_0j0
  · exact n4428_0_0j1
  · exact n4428_0_0j2
  · exact n4428_0_0j3
  · exact n4428_0_0j4
  · exact n4428_0_0j5
  · exact n4428_0_0j6
  · exact n4428_0_0j7
  · exact n4428_0_0j8
  · exact n4428_0_0j9
  · exact n4428_0_0j10
private theorem n4429_0_0j0 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t0
private theorem n4429_0_0j1 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t1
private theorem n4429_0_0j2 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t2
private theorem n4429_0_0j3 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t3
private theorem n4429_0_0j5 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t5
private theorem n4429_0_0j6 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4429_0_0v (fun _ => activeSpan127) n4429_0_0t6
private theorem n4429_0_0j7 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t7
private theorem n4429_0_0j8 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t8
private theorem n4429_0_0j9 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4429_0_0v (by simp) n4429_0_0t9
private theorem n4429_0_0j4 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4429_valid endpointValue4430_valid endpointPass4429_4
private theorem n4429_0_0j10 : SpanFeatureComponent (atomOwner ⟨4429,by decide⟩) 127 (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) (⟨450243037,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4429_valid endpointValue4430_valid endpointPass4429_10
theorem atomReplay4429 : Numerics.SpanFeatureBounds (atomOwner ⟨4429,by decide⟩) (atomSpan ⟨4429,by decide⟩) (atomLeft ⟨4429,by decide⟩) (atomRight ⟨4429,by decide⟩) := by
  have hs : atomSpan ⟨4429,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4429,by decide⟩ = (⟨28815178157,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4429,by decide⟩ = (⟨450243037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4429_0_0j0
  · exact n4429_0_0j1
  · exact n4429_0_0j2
  · exact n4429_0_0j3
  · exact n4429_0_0j4
  · exact n4429_0_0j5
  · exact n4429_0_0j6
  · exact n4429_0_0j7
  · exact n4429_0_0j8
  · exact n4429_0_0j9
  · exact n4429_0_0j10
private theorem n4430_0_0j0 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t0
private theorem n4430_0_0j1 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t1
private theorem n4430_0_0j2 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t2
private theorem n4430_0_0j3 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t3
private theorem n4430_0_0j5 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t5
private theorem n4430_0_0j6 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4430_0_0v (fun _ => activeSpan127) n4430_0_0t6
private theorem n4430_0_0j7 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t7
private theorem n4430_0_0j8 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t8
private theorem n4430_0_0j9 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4430_0_0v (by simp) n4430_0_0t9
private theorem n4430_0_0j4 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4430_valid endpointValue4431_valid endpointPass4430_4
private theorem n4430_0_0j10 : SpanFeatureComponent (atomOwner ⟨4430,by decide⟩) 127 (⟨450243037,707788800,by decide,by decide⟩ : ℚ) (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4430_valid endpointValue4431_valid endpointPass4430_10
theorem atomReplay4430 : Numerics.SpanFeatureBounds (atomOwner ⟨4430,by decide⟩) (atomSpan ⟨4430,by decide⟩) (atomLeft ⟨4430,by decide⟩) (atomRight ⟨4430,by decide⟩) := by
  have hs : atomSpan ⟨4430,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4430,by decide⟩ = (⟨450243037,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4430,by decide⟩ = (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4430_0_0j0
  · exact n4430_0_0j1
  · exact n4430_0_0j2
  · exact n4430_0_0j3
  · exact n4430_0_0j4
  · exact n4430_0_0j5
  · exact n4430_0_0j6
  · exact n4430_0_0j7
  · exact n4430_0_0j8
  · exact n4430_0_0j9
  · exact n4430_0_0j10
private theorem n4431_0_0j0 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t0
private theorem n4431_0_0j1 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t1
private theorem n4431_0_0j2 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t2
private theorem n4431_0_0j3 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t3
private theorem n4431_0_0j5 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t5
private theorem n4431_0_0j6 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4431_0_0v (fun _ => activeSpan127) n4431_0_0t6
private theorem n4431_0_0j7 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t7
private theorem n4431_0_0j8 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t8
private theorem n4431_0_0j9 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4431_0_0v (by simp) n4431_0_0t9
private theorem n4431_0_0j4 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4431_valid endpointValue4432_valid endpointPass4431_4
private theorem n4431_0_0j10 : SpanFeatureComponent (atomOwner ⟨4431,by decide⟩) 127 (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4431_valid endpointValue4432_valid endpointPass4431_10
theorem atomReplay4431 : Numerics.SpanFeatureBounds (atomOwner ⟨4431,by decide⟩) (atomSpan ⟨4431,by decide⟩) (atomLeft ⟨4431,by decide⟩) (atomRight ⟨4431,by decide⟩) := by
  have hs : atomSpan ⟨4431,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4431,by decide⟩ = (⟨1067256721,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4431,by decide⟩ = (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4431_0_0j0
  · exact n4431_0_0j1
  · exact n4431_0_0j2
  · exact n4431_0_0j3
  · exact n4431_0_0j4
  · exact n4431_0_0j5
  · exact n4431_0_0j6
  · exact n4431_0_0j7
  · exact n4431_0_0j8
  · exact n4431_0_0j9
  · exact n4431_0_0j10
private theorem n4432_0_0j0 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t0
private theorem n4432_0_0j1 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t1
private theorem n4432_0_0j2 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t2
private theorem n4432_0_0j3 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t3
private theorem n4432_0_0j5 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t5
private theorem n4432_0_0j6 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4432_0_0v (fun _ => activeSpan127) n4432_0_0t6
private theorem n4432_0_0j7 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t7
private theorem n4432_0_0j8 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t8
private theorem n4432_0_0j9 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4432_0_0v (by simp) n4432_0_0t9
private theorem n4432_0_0j4 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4432_valid endpointValue4433_valid endpointPass4432_4
private theorem n4432_0_0j10 : SpanFeatureComponent (atomOwner ⟨4432,by decide⟩) 127 (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4432_valid endpointValue4433_valid endpointPass4432_10
theorem atomReplay4432 : Numerics.SpanFeatureBounds (atomOwner ⟨4432,by decide⟩) (atomSpan ⟨4432,by decide⟩) (atomLeft ⟨4432,by decide⟩) (atomRight ⟨4432,by decide⟩) := by
  have hs : atomSpan ⟨4432,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4432,by decide⟩ = (⟨3602038681,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4432,by decide⟩ = (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4432_0_0j0
  · exact n4432_0_0j1
  · exact n4432_0_0j2
  · exact n4432_0_0j3
  · exact n4432_0_0j4
  · exact n4432_0_0j5
  · exact n4432_0_0j6
  · exact n4432_0_0j7
  · exact n4432_0_0j8
  · exact n4432_0_0j9
  · exact n4432_0_0j10
private theorem n4433_0_0j0 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t0
private theorem n4433_0_0j1 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t1
private theorem n4433_0_0j2 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t2
private theorem n4433_0_0j3 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t3
private theorem n4433_0_0j5 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t5
private theorem n4433_0_0j6 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4433_0_0v (fun _ => activeSpan127) n4433_0_0t6
private theorem n4433_0_0j7 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t7
private theorem n4433_0_0j8 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t8
private theorem n4433_0_0j9 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4433_0_0v (by simp) n4433_0_0t9
private theorem n4433_0_0j4 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4433_valid endpointValue4434_valid endpointPass4433_4
private theorem n4433_0_0j10 : SpanFeatureComponent (atomOwner ⟨4433,by decide⟩) 127 (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) (⟨260571,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4433_valid endpointValue4434_valid endpointPass4433_10
theorem atomReplay4433 : Numerics.SpanFeatureBounds (atomOwner ⟨4433,by decide⟩) (atomSpan ⟨4433,by decide⟩) (atomLeft ⟨4433,by decide⟩) (atomRight ⟨4433,by decide⟩) := by
  have hs : atomSpan ⟨4433,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4433,by decide⟩ = (⟨5763337661,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4433,by decide⟩ = (⟨260571,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4433_0_0j0
  · exact n4433_0_0j1
  · exact n4433_0_0j2
  · exact n4433_0_0j3
  · exact n4433_0_0j4
  · exact n4433_0_0j5
  · exact n4433_0_0j6
  · exact n4433_0_0j7
  · exact n4433_0_0j8
  · exact n4433_0_0j9
  · exact n4433_0_0j10
private theorem n4434_0_0j0 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t0
private theorem n4434_0_0j1 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t1
private theorem n4434_0_0j2 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t2
private theorem n4434_0_0j3 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t3
private theorem n4434_0_0j5 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t5
private theorem n4434_0_0j6 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4434_0_0v (fun _ => activeSpan127) n4434_0_0t6
private theorem n4434_0_0j7 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t7
private theorem n4434_0_0j8 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t8
private theorem n4434_0_0j9 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4434_0_0v (by simp) n4434_0_0t9
private theorem n4434_0_0j4 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4434_valid endpointValue4435_valid endpointPass4434_4
private theorem n4434_0_0j10 : SpanFeatureComponent (atomOwner ⟨4434,by decide⟩) 127 (⟨260571,409600,by decide,by decide⟩ : ℚ) (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4434_valid endpointValue4435_valid endpointPass4434_10
theorem atomReplay4434 : Numerics.SpanFeatureBounds (atomOwner ⟨4434,by decide⟩) (atomSpan ⟨4434,by decide⟩) (atomLeft ⟨4434,by decide⟩) (atomRight ⟨4434,by decide⟩) := by
  have hs : atomSpan ⟨4434,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4434,by decide⟩ = (⟨260571,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4434,by decide⟩ = (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4434_0_0j0
  · exact n4434_0_0j1
  · exact n4434_0_0j2
  · exact n4434_0_0j3
  · exact n4434_0_0j4
  · exact n4434_0_0j5
  · exact n4434_0_0j6
  · exact n4434_0_0j7
  · exact n4434_0_0j8
  · exact n4434_0_0j9
  · exact n4434_0_0j10
private theorem n4435_0_0j0 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t0
private theorem n4435_0_0j1 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t1
private theorem n4435_0_0j2 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t2
private theorem n4435_0_0j3 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t3
private theorem n4435_0_0j5 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t5
private theorem n4435_0_0j6 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4435_0_0v (fun _ => activeSpan127) n4435_0_0t6
private theorem n4435_0_0j7 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t7
private theorem n4435_0_0j8 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t8
private theorem n4435_0_0j9 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4435_0_0v (by simp) n4435_0_0t9
private theorem n4435_0_0j4 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4435_valid endpointValue4436_valid endpointPass4435_4
private theorem n4435_0_0j10 : SpanFeatureComponent (atomOwner ⟨4435,by decide⟩) 127 (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4435_valid endpointValue4436_valid endpointPass4435_10
theorem atomReplay4435 : Numerics.SpanFeatureBounds (atomOwner ⟨4435,by decide⟩) (atomSpan ⟨4435,by decide⟩) (atomLeft ⟨4435,by decide⟩) (atomRight ⟨4435,by decide⟩) := by
  have hs : atomSpan ⟨4435,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4435,by decide⟩ = (⟨28817448623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4435,by decide⟩ = (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4435_0_0j0
  · exact n4435_0_0j1
  · exact n4435_0_0j2
  · exact n4435_0_0j3
  · exact n4435_0_0j4
  · exact n4435_0_0j5
  · exact n4435_0_0j6
  · exact n4435_0_0j7
  · exact n4435_0_0j8
  · exact n4435_0_0j9
  · exact n4435_0_0j10
private theorem n4436_0_0j0 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t0
private theorem n4436_0_0j1 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t1
private theorem n4436_0_0j2 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t2
private theorem n4436_0_0j3 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t3
private theorem n4436_0_0j5 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t5
private theorem n4436_0_0j6 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4436_0_0v (fun _ => activeSpan127) n4436_0_0t6
private theorem n4436_0_0j7 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t7
private theorem n4436_0_0j8 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t8
private theorem n4436_0_0j9 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4436_0_0v (by simp) n4436_0_0t9
private theorem n4436_0_0j4 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4436_valid endpointValue4437_valid endpointPass4436_4
private theorem n4436_0_0j10 : SpanFeatureComponent (atomOwner ⟨4436,by decide⟩) 127 (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4436_valid endpointValue4437_valid endpointPass4436_10
theorem atomReplay4436 : Numerics.SpanFeatureBounds (atomOwner ⟨4436,by decide⟩) (atomSpan ⟨4436,by decide⟩) (atomLeft ⟨4436,by decide⟩) (atomRight ⟨4436,by decide⟩) := by
  have hs : atomSpan ⟨4436,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4436,by decide⟩ = (⟨3602228759,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4436,by decide⟩ = (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4436_0_0j0
  · exact n4436_0_0j1
  · exact n4436_0_0j2
  · exact n4436_0_0j3
  · exact n4436_0_0j4
  · exact n4436_0_0j5
  · exact n4436_0_0j6
  · exact n4436_0_0j7
  · exact n4436_0_0j8
  · exact n4436_0_0j9
  · exact n4436_0_0j10
private theorem n4437_0_0j0 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t0
private theorem n4437_0_0j1 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t1
private theorem n4437_0_0j2 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t2
private theorem n4437_0_0j3 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t3
private theorem n4437_0_0j5 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t5
private theorem n4437_0_0j6 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4437_0_0v (fun _ => activeSpan127) n4437_0_0t6
private theorem n4437_0_0j7 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t7
private theorem n4437_0_0j8 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t8
private theorem n4437_0_0j9 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4437_0_0v (by simp) n4437_0_0t9
private theorem n4437_0_0j4 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4437_valid endpointValue4438_valid endpointPass4437_4
private theorem n4437_0_0j10 : SpanFeatureComponent (atomOwner ⟨4437,by decide⟩) 127 (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) (⟨90058111,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4437_valid endpointValue4438_valid endpointPass4437_10
theorem atomReplay4437 : Numerics.SpanFeatureBounds (atomOwner ⟨4437,by decide⟩) (atomSpan ⟨4437,by decide⟩) (atomLeft ⟨4437,by decide⟩) (atomRight ⟨4437,by decide⟩) := by
  have hs : atomSpan ⟨4437,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4437,by decide⟩ = (⟨1067341199,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4437,by decide⟩ = (⟨90058111,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4437_0_0j0
  · exact n4437_0_0j1
  · exact n4437_0_0j2
  · exact n4437_0_0j3
  · exact n4437_0_0j4
  · exact n4437_0_0j5
  · exact n4437_0_0j6
  · exact n4437_0_0j7
  · exact n4437_0_0j8
  · exact n4437_0_0j9
  · exact n4437_0_0j10
private theorem n4438_0_0j0 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t0
private theorem n4438_0_0j1 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t1
private theorem n4438_0_0j2 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t2
private theorem n4438_0_0j3 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t3
private theorem n4438_0_0j5 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t5
private theorem n4438_0_0j6 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4438_0_0v (fun _ => activeSpan127) n4438_0_0t6
private theorem n4438_0_0j7 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t7
private theorem n4438_0_0j8 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t8
private theorem n4438_0_0j9 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4438_0_0v (by simp) n4438_0_0t9
private theorem n4438_0_0j4 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4438_valid endpointValue4439_valid endpointPass4438_4
private theorem n4438_0_0j10 : SpanFeatureComponent (atomOwner ⟨4438,by decide⟩) 127 (⟨90058111,141557760,by decide,by decide⟩ : ℚ) (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4438_valid endpointValue4439_valid endpointPass4438_10
theorem atomReplay4438 : Numerics.SpanFeatureBounds (atomOwner ⟨4438,by decide⟩) (atomSpan ⟨4438,by decide⟩) (atomLeft ⟨4438,by decide⟩) (atomRight ⟨4438,by decide⟩) := by
  have hs : atomSpan ⟨4438,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4438,by decide⟩ = (⟨90058111,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4438,by decide⟩ = (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4438_0_0j0
  · exact n4438_0_0j1
  · exact n4438_0_0j2
  · exact n4438_0_0j3
  · exact n4438_0_0j4
  · exact n4438_0_0j5
  · exact n4438_0_0j6
  · exact n4438_0_0j7
  · exact n4438_0_0j8
  · exact n4438_0_0j9
  · exact n4438_0_0j10
private theorem n4439_0_0j0 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t0
private theorem n4439_0_0j1 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t1
private theorem n4439_0_0j2 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t2
private theorem n4439_0_0j3 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t3
private theorem n4439_0_0j5 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t5
private theorem n4439_0_0j6 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4439_0_0v (fun _ => activeSpan127) n4439_0_0t6
private theorem n4439_0_0j7 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t7
private theorem n4439_0_0j8 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t8
private theorem n4439_0_0j9 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4439_0_0v (by simp) n4439_0_0t9
private theorem n4439_0_0j4 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4439_valid endpointValue4440_valid endpointPass4439_4
private theorem n4439_0_0j10 : SpanFeatureComponent (atomOwner ⟨4439,by decide⟩) 127 (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) (⟨133422983,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4439_valid endpointValue4440_valid endpointPass4439_10
theorem atomReplay4439 : Numerics.SpanFeatureBounds (atomOwner ⟨4439,by decide⟩) (atomSpan ⟨4439,by decide⟩) (atomLeft ⟨4439,by decide⟩) (atomRight ⟨4439,by decide⟩) := by
  have hs : atomSpan ⟨4439,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4439,by decide⟩ = (⟨28818979507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4439,by decide⟩ = (⟨133422983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4439_0_0j0
  · exact n4439_0_0j1
  · exact n4439_0_0j2
  · exact n4439_0_0j3
  · exact n4439_0_0j4
  · exact n4439_0_0j5
  · exact n4439_0_0j6
  · exact n4439_0_0j7
  · exact n4439_0_0j8
  · exact n4439_0_0j9
  · exact n4439_0_0j10
private theorem n4440_0_0j0 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t0
private theorem n4440_0_0j1 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t1
private theorem n4440_0_0j2 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t2
private theorem n4440_0_0j3 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t3
private theorem n4440_0_0j5 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t5
private theorem n4440_0_0j6 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4440_0_0v (fun _ => activeSpan127) n4440_0_0t6
private theorem n4440_0_0j7 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t7
private theorem n4440_0_0j8 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t8
private theorem n4440_0_0j9 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4440_0_0v (by simp) n4440_0_0t9
private theorem n4440_0_0j4 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4440_valid endpointValue4441_valid endpointPass4440_4
private theorem n4440_0_0j10 : SpanFeatureComponent (atomOwner ⟨4440,by decide⟩) 127 (⟨133422983,209715200,by decide,by decide⟩ : ℚ) (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4440_valid endpointValue4441_valid endpointPass4440_10
theorem atomReplay4440 : Numerics.SpanFeatureBounds (atomOwner ⟨4440,by decide⟩) (atomSpan ⟨4440,by decide⟩) (atomLeft ⟨4440,by decide⟩) (atomRight ⟨4440,by decide⟩) := by
  have hs : atomSpan ⟨4440,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4440,by decide⟩ = (⟨133422983,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4440,by decide⟩ = (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4440_0_0j0
  · exact n4440_0_0j1
  · exact n4440_0_0j2
  · exact n4440_0_0j3
  · exact n4440_0_0j4
  · exact n4440_0_0j5
  · exact n4440_0_0j6
  · exact n4440_0_0j7
  · exact n4440_0_0j8
  · exact n4440_0_0j9
  · exact n4440_0_0j10
private theorem n4441_0_0j0 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t0
private theorem n4441_0_0j1 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t1
private theorem n4441_0_0j2 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t2
private theorem n4441_0_0j3 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t3
private theorem n4441_0_0j5 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t5
private theorem n4441_0_0j6 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4441_0_0v (fun _ => activeSpan127) n4441_0_0t6
private theorem n4441_0_0j7 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t7
private theorem n4441_0_0j8 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t8
private theorem n4441_0_0j9 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4441_0_0v (by simp) n4441_0_0t9
private theorem n4441_0_0j4 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4441_valid endpointValue4442_valid endpointPass4441_4
private theorem n4441_0_0j10 : SpanFeatureComponent (atomOwner ⟨4441,by decide⟩) 127 (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) (⟨56289329,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4441_valid endpointValue4442_valid endpointPass4441_10
theorem atomReplay4441 : Numerics.SpanFeatureBounds (atomOwner ⟨4441,by decide⟩) (atomSpan ⟨4441,by decide⟩) (atomLeft ⟨4441,by decide⟩) (atomRight ⟨4441,by decide⟩) := by
  have hs : atomSpan ⟨4441,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4441,by decide⟩ = (⟨28819749977,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4441,by decide⟩ = (⟨56289329,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4441_0_0j0
  · exact n4441_0_0j1
  · exact n4441_0_0j2
  · exact n4441_0_0j3
  · exact n4441_0_0j4
  · exact n4441_0_0j5
  · exact n4441_0_0j6
  · exact n4441_0_0j7
  · exact n4441_0_0j8
  · exact n4441_0_0j9
  · exact n4441_0_0j10
private theorem n4442_0_0j0 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t0
private theorem n4442_0_0j1 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t1
private theorem n4442_0_0j2 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t2
private theorem n4442_0_0j3 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t3
private theorem n4442_0_0j5 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t5
private theorem n4442_0_0j6 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4442_0_0v (fun _ => activeSpan127) n4442_0_0t6
private theorem n4442_0_0j7 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t7
private theorem n4442_0_0j8 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t8
private theorem n4442_0_0j9 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4442_0_0v (by simp) n4442_0_0t9
private theorem n4442_0_0j4 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4442_valid endpointValue4443_valid endpointPass4442_4
private theorem n4442_0_0j10 : SpanFeatureComponent (atomOwner ⟨4442,by decide⟩) 127 (⟨56289329,88473600,by decide,by decide⟩ : ℚ) (⟨213485361,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4442_valid endpointValue4443_valid endpointPass4442_10
theorem atomReplay4442 : Numerics.SpanFeatureBounds (atomOwner ⟨4442,by decide⟩) (atomSpan ⟨4442,by decide⟩) (atomLeft ⟨4442,by decide⟩) (atomRight ⟨4442,by decide⟩) := by
  have hs : atomSpan ⟨4442,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4442,by decide⟩ = (⟨56289329,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4442,by decide⟩ = (⟨213485361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4442_0_0j0
  · exact n4442_0_0j1
  · exact n4442_0_0j2
  · exact n4442_0_0j3
  · exact n4442_0_0j4
  · exact n4442_0_0j5
  · exact n4442_0_0j6
  · exact n4442_0_0j7
  · exact n4442_0_0j8
  · exact n4442_0_0j9
  · exact n4442_0_0j10
private theorem n4443_0_0j0 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t0
private theorem n4443_0_0j1 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t1
private theorem n4443_0_0j2 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t2
private theorem n4443_0_0j3 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t3
private theorem n4443_0_0j5 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t5
private theorem n4443_0_0j6 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4443_0_0v (fun _ => activeSpan127) n4443_0_0t6
private theorem n4443_0_0j7 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t7
private theorem n4443_0_0j8 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t8
private theorem n4443_0_0j9 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4443_0_0v (by simp) n4443_0_0t9
private theorem n4443_0_0j4 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4443_valid endpointValue4444_valid endpointPass4443_4
private theorem n4443_0_0j10 : SpanFeatureComponent (atomOwner ⟨4443,by decide⟩) 127 (⟨213485361,335544320,by decide,by decide⟩ : ℚ) (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4443_valid endpointValue4444_valid endpointPass4443_10
theorem atomReplay4443 : Numerics.SpanFeatureBounds (atomOwner ⟨4443,by decide⟩) (atomSpan ⟨4443,by decide⟩) (atomLeft ⟨4443,by decide⟩) (atomRight ⟨4443,by decide⟩) := by
  have hs : atomSpan ⟨4443,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4443,by decide⟩ = (⟨213485361,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4443,by decide⟩ = (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4443_0_0j0
  · exact n4443_0_0j1
  · exact n4443_0_0j2
  · exact n4443_0_0j3
  · exact n4443_0_0j4
  · exact n4443_0_0j5
  · exact n4443_0_0j6
  · exact n4443_0_0j7
  · exact n4443_0_0j8
  · exact n4443_0_0j9
  · exact n4443_0_0j10
private theorem n4444_0_0j0 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t0
private theorem n4444_0_0j1 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t1
private theorem n4444_0_0j2 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t2
private theorem n4444_0_0j3 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t3
private theorem n4444_0_0j5 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t5
private theorem n4444_0_0j6 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4444_0_0v (fun _ => activeSpan127) n4444_0_0t6
private theorem n4444_0_0j7 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t7
private theorem n4444_0_0j8 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t8
private theorem n4444_0_0j9 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4444_0_0v (by simp) n4444_0_0t9
private theorem n4444_0_0j4 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4444_valid endpointValue4445_valid endpointPass4444_4
private theorem n4444_0_0j10 : SpanFeatureComponent (atomOwner ⟨4444,by decide⟩) 127 (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4444_valid endpointValue4445_valid endpointPass4444_10
theorem atomReplay4444 : Numerics.SpanFeatureBounds (atomOwner ⟨4444,by decide⟩) (atomSpan ⟨4444,by decide⟩) (atomLeft ⟨4444,by decide⟩) (atomRight ⟨4444,by decide⟩) := by
  have hs : atomSpan ⟨4444,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4444,by decide⟩ = (⟨3602613979,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4444,by decide⟩ = (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4444_0_0j0
  · exact n4444_0_0j1
  · exact n4444_0_0j2
  · exact n4444_0_0j3
  · exact n4444_0_0j4
  · exact n4444_0_0j5
  · exact n4444_0_0j6
  · exact n4444_0_0j7
  · exact n4444_0_0j8
  · exact n4444_0_0j9
  · exact n4444_0_0j10
private theorem n4445_0_0j0 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t0
private theorem n4445_0_0j1 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t1
private theorem n4445_0_0j2 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t2
private theorem n4445_0_0j3 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t3
private theorem n4445_0_0j5 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t5
private theorem n4445_0_0j6 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4445_0_0v (fun _ => activeSpan127) n4445_0_0t6
private theorem n4445_0_0j7 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t7
private theorem n4445_0_0j8 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t8
private theorem n4445_0_0j9 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4445_0_0v (by simp) n4445_0_0t9
private theorem n4445_0_0j4 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4445_valid endpointValue4446_valid endpointPass4445_4
private theorem n4445_0_0j10 : SpanFeatureComponent (atomOwner ⟨4445,by decide⟩) 127 (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) (⟨16679219,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4445_valid endpointValue4446_valid endpointPass4445_10
theorem atomReplay4445 : Numerics.SpanFeatureBounds (atomOwner ⟨4445,by decide⟩) (atomSpan ⟨4445,by decide⟩) (atomLeft ⟨4445,by decide⟩) (atomRight ⟨4445,by decide⟩) := by
  have hs : atomSpan ⟨4445,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4445,by decide⟩ = (⟨28821300733,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4445,by decide⟩ = (⟨16679219,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4445_0_0j0
  · exact n4445_0_0j1
  · exact n4445_0_0j2
  · exact n4445_0_0j3
  · exact n4445_0_0j4
  · exact n4445_0_0j5
  · exact n4445_0_0j6
  · exact n4445_0_0j7
  · exact n4445_0_0j8
  · exact n4445_0_0j9
  · exact n4445_0_0j10
private theorem n4446_0_0j0 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t0
private theorem n4446_0_0j1 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t1
private theorem n4446_0_0j2 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t2
private theorem n4446_0_0j3 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t3
private theorem n4446_0_0j5 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t5
private theorem n4446_0_0j6 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4446_0_0v (fun _ => activeSpan127) n4446_0_0t6
private theorem n4446_0_0j7 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t7
private theorem n4446_0_0j8 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t8
private theorem n4446_0_0j9 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4446_0_0v (by simp) n4446_0_0t9
private theorem n4446_0_0j4 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4446_valid endpointValue4447_valid endpointPass4446_4
private theorem n4446_0_0j10 : SpanFeatureComponent (atomOwner ⟨4446,by decide⟩) 127 (⟨16679219,26214400,by decide,by decide⟩ : ℚ) (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4446_valid endpointValue4447_valid endpointPass4446_10
theorem atomReplay4446 : Numerics.SpanFeatureBounds (atomOwner ⟨4446,by decide⟩) (atomSpan ⟨4446,by decide⟩) (atomLeft ⟨4446,by decide⟩) (atomRight ⟨4446,by decide⟩) := by
  have hs : atomSpan ⟨4446,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4446,by decide⟩ = (⟨16679219,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4446,by decide⟩ = (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4446_0_0j0
  · exact n4446_0_0j1
  · exact n4446_0_0j2
  · exact n4446_0_0j3
  · exact n4446_0_0j4
  · exact n4446_0_0j5
  · exact n4446_0_0j6
  · exact n4446_0_0j7
  · exact n4446_0_0j8
  · exact n4446_0_0j9
  · exact n4446_0_0j10
private theorem n4447_0_0j0 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t0
private theorem n4447_0_0j1 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t1
private theorem n4447_0_0j2 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t2
private theorem n4447_0_0j3 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t3
private theorem n4447_0_0j5 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t5
private theorem n4447_0_0j6 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4447_0_0v (fun _ => activeSpan127) n4447_0_0t6
private theorem n4447_0_0j7 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t7
private theorem n4447_0_0j8 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t8
private theorem n4447_0_0j9 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4447_0_0v (by simp) n4447_0_0t9
private theorem n4447_0_0j4 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4447_valid endpointValue4448_valid endpointPass4447_4
private theorem n4447_0_0j10 : SpanFeatureComponent (atomOwner ⟨4447,by decide⟩) 127 (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) (⟨144112361,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4447_valid endpointValue4448_valid endpointPass4447_10
theorem atomReplay4447 : Numerics.SpanFeatureBounds (atomOwner ⟨4447,by decide⟩) (atomSpan ⟨4447,by decide⟩) (atomLeft ⟨4447,by decide⟩) (atomRight ⟨4447,by decide⟩) := by
  have hs : atomSpan ⟨4447,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4447,by decide⟩ = (⟨28822080923,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4447,by decide⟩ = (⟨144112361,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4447_0_0j0
  · exact n4447_0_0j1
  · exact n4447_0_0j2
  · exact n4447_0_0j3
  · exact n4447_0_0j4
  · exact n4447_0_0j5
  · exact n4447_0_0j6
  · exact n4447_0_0j7
  · exact n4447_0_0j8
  · exact n4447_0_0j9
  · exact n4447_0_0j10

theorem replayPart138 : CoversIndices AtomReplayed 4416 4448 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4416 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4416
  · intro h
    exact atomReplay4417
  · intro h
    exact atomReplay4418
  · intro h
    exact atomReplay4419
  · intro h
    exact atomReplay4420
  · intro h
    exact atomReplay4421
  · intro h
    exact atomReplay4422
  · intro h
    exact atomReplay4423
  · intro h
    exact atomReplay4424
  · intro h
    exact atomReplay4425
  · intro h
    exact atomReplay4426
  · intro h
    exact atomReplay4427
  · intro h
    exact atomReplay4428
  · intro h
    exact atomReplay4429
  · intro h
    exact atomReplay4430
  · intro h
    exact atomReplay4431
  · intro h
    exact atomReplay4432
  · intro h
    exact atomReplay4433
  · intro h
    exact atomReplay4434
  · intro h
    exact atomReplay4435
  · intro h
    exact atomReplay4436
  · intro h
    exact atomReplay4437
  · intro h
    exact atomReplay4438
  · intro h
    exact atomReplay4439
  · intro h
    exact atomReplay4440
  · intro h
    exact atomReplay4441
  · intro h
    exact atomReplay4442
  · intro h
    exact atomReplay4443
  · intro h
    exact atomReplay4444
  · intro h
    exact atomReplay4445
  · intro h
    exact atomReplay4446
  · intro h
    exact atomReplay4447
end Frankl.CertificateFeature
