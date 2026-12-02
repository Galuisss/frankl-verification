import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part137
import Frankl.CertificateFeatureReplay.Part135
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4384_0_0j0 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t0
private theorem n4384_0_0j1 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t1
private theorem n4384_0_0j2 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t2
private theorem n4384_0_0j3 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t3
private theorem n4384_0_0j5 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t5
private theorem n4384_0_0j6 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4384_0_0v (fun _ => activeSpan127) n4384_0_0t6
private theorem n4384_0_0j7 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t7
private theorem n4384_0_0j8 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t8
private theorem n4384_0_0j9 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4384_0_0v (by simp) n4384_0_0t9
private theorem n4384_0_0j4 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4384_valid endpointValue4385_valid endpointPass4384_4
private theorem n4384_0_0j10 : SpanFeatureComponent (atomOwner ⟨4384,by decide⟩) 127 (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4384_valid endpointValue4385_valid endpointPass4384_10
theorem atomReplay4384 : Numerics.SpanFeatureBounds (atomOwner ⟨4384,by decide⟩) (atomSpan ⟨4384,by decide⟩) (atomLeft ⟨4384,by decide⟩) (atomRight ⟨4384,by decide⟩) := by
  have hs : atomSpan ⟨4384,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4384,by decide⟩ = (⟨3599908129,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4384,by decide⟩ = (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4384_0_0j0
  · exact n4384_0_0j1
  · exact n4384_0_0j2
  · exact n4384_0_0j3
  · exact n4384_0_0j4
  · exact n4384_0_0j5
  · exact n4384_0_0j6
  · exact n4384_0_0j7
  · exact n4384_0_0j8
  · exact n4384_0_0j9
  · exact n4384_0_0j10
private theorem n4385_0_0j0 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t0
private theorem n4385_0_0j1 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t1
private theorem n4385_0_0j2 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t2
private theorem n4385_0_0j3 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t3
private theorem n4385_0_0j5 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t5
private theorem n4385_0_0j6 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4385_0_0v (fun _ => activeSpan127) n4385_0_0t6
private theorem n4385_0_0j7 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t7
private theorem n4385_0_0j8 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t8
private theorem n4385_0_0j9 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4385_0_0v (by simp) n4385_0_0t9
private theorem n4385_0_0j4 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4385_valid endpointValue4386_valid endpointPass4385_4
private theorem n4385_0_0j10 : SpanFeatureComponent (atomOwner ⟨4385,by decide⟩) 127 (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) (⟨4069,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4385_valid endpointValue4386_valid endpointPass4385_10
theorem atomReplay4385 : Numerics.SpanFeatureBounds (atomOwner ⟨4385,by decide⟩) (atomSpan ⟨4385,by decide⟩) (atomLeft ⟨4385,by decide⟩) (atomRight ⟨4385,by decide⟩) := by
  have hs : atomSpan ⟨4385,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4385,by decide⟩ = (⟨28799595073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4385,by decide⟩ = (⟨4069,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4385_0_0j0
  · exact n4385_0_0j1
  · exact n4385_0_0j2
  · exact n4385_0_0j3
  · exact n4385_0_0j4
  · exact n4385_0_0j5
  · exact n4385_0_0j6
  · exact n4385_0_0j7
  · exact n4385_0_0j8
  · exact n4385_0_0j9
  · exact n4385_0_0j10
private theorem n4386_0_0j0 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t0
private theorem n4386_0_0j1 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t1
private theorem n4386_0_0j2 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t2
private theorem n4386_0_0j3 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t3
private theorem n4386_0_0j5 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t5
private theorem n4386_0_0j6 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4386_0_0v (fun _ => activeSpan127) n4386_0_0t6
private theorem n4386_0_0j7 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t7
private theorem n4386_0_0j8 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t8
private theorem n4386_0_0j9 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4386_0_0v (by simp) n4386_0_0t9
private theorem n4386_0_0j4 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4386_valid endpointValue4387_valid endpointPass4386_4
private theorem n4386_0_0j10 : SpanFeatureComponent (atomOwner ⟨4386,by decide⟩) 127 (⟨4069,6400,by decide,by decide⟩ : ℚ) (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4386_valid endpointValue4387_valid endpointPass4386_10
theorem atomReplay4386 : Numerics.SpanFeatureBounds (atomOwner ⟨4386,by decide⟩) (atomSpan ⟨4386,by decide⟩) (atomLeft ⟨4386,by decide⟩) (atomRight ⟨4386,by decide⟩) := by
  have hs : atomSpan ⟨4386,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4386,by decide⟩ = (⟨4069,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4386,by decide⟩ = (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4386_0_0j0
  · exact n4386_0_0j1
  · exact n4386_0_0j2
  · exact n4386_0_0j3
  · exact n4386_0_0j4
  · exact n4386_0_0j5
  · exact n4386_0_0j6
  · exact n4386_0_0j7
  · exact n4386_0_0j8
  · exact n4386_0_0j9
  · exact n4386_0_0j10
private theorem n4387_0_0j0 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t0
private theorem n4387_0_0j1 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t1
private theorem n4387_0_0j2 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t2
private theorem n4387_0_0j3 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t3
private theorem n4387_0_0j5 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t5
private theorem n4387_0_0j6 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4387_0_0v (fun _ => activeSpan127) n4387_0_0t6
private theorem n4387_0_0j7 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t7
private theorem n4387_0_0j8 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t8
private theorem n4387_0_0j9 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4387_0_0v (by simp) n4387_0_0t9
private theorem n4387_0_0j4 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4387_valid endpointValue4388_valid endpointPass4387_4
private theorem n4387_0_0j10 : SpanFeatureComponent (atomOwner ⟨4387,by decide⟩) 127 (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4387_valid endpointValue4388_valid endpointPass4387_10
theorem atomReplay4387 : Numerics.SpanFeatureBounds (atomOwner ⟨4387,by decide⟩) (atomSpan ⟨4387,by decide⟩) (atomLeft ⟨4387,by decide⟩) (atomRight ⟨4387,by decide⟩) := by
  have hs : atomSpan ⟨4387,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4387,by decide⟩ = (⟨28800258623,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4387,by decide⟩ = (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4387_0_0j0
  · exact n4387_0_0j1
  · exact n4387_0_0j2
  · exact n4387_0_0j3
  · exact n4387_0_0j4
  · exact n4387_0_0j5
  · exact n4387_0_0j6
  · exact n4387_0_0j7
  · exact n4387_0_0j8
  · exact n4387_0_0j9
  · exact n4387_0_0j10
private theorem n4388_0_0j0 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t0
private theorem n4388_0_0j1 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t1
private theorem n4388_0_0j2 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t2
private theorem n4388_0_0j3 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t3
private theorem n4388_0_0j5 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t5
private theorem n4388_0_0j6 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4388_0_0v (fun _ => activeSpan127) n4388_0_0t6
private theorem n4388_0_0j7 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t7
private theorem n4388_0_0j8 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t8
private theorem n4388_0_0j9 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4388_0_0v (by simp) n4388_0_0t9
private theorem n4388_0_0j4 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4388_valid endpointValue4389_valid endpointPass4388_4
private theorem n4388_0_0j10 : SpanFeatureComponent (atomOwner ⟨4388,by decide⟩) 127 (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4388_valid endpointValue4389_valid endpointPass4388_10
theorem atomReplay4388 : Numerics.SpanFeatureBounds (atomOwner ⟨4388,by decide⟩) (atomSpan ⟨4388,by decide⟩) (atomLeft ⟨4388,by decide⟩) (atomRight ⟨4388,by decide⟩) := by
  have hs : atomSpan ⟨4388,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4388,by decide⟩ = (⟨720014803,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4388,by decide⟩ = (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4388_0_0j0
  · exact n4388_0_0j1
  · exact n4388_0_0j2
  · exact n4388_0_0j3
  · exact n4388_0_0j4
  · exact n4388_0_0j5
  · exact n4388_0_0j6
  · exact n4388_0_0j7
  · exact n4388_0_0j8
  · exact n4388_0_0j9
  · exact n4388_0_0j10
private theorem n4389_0_0j0 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t0
private theorem n4389_0_0j1 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t1
private theorem n4389_0_0j2 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t2
private theorem n4389_0_0j3 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t3
private theorem n4389_0_0j5 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t5
private theorem n4389_0_0j6 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4389_0_0v (fun _ => activeSpan127) n4389_0_0t6
private theorem n4389_0_0j7 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t7
private theorem n4389_0_0j8 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t8
private theorem n4389_0_0j9 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4389_0_0v (by simp) n4389_0_0t9
private theorem n4389_0_0j4 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4389_valid endpointValue4390_valid endpointPass4389_4
private theorem n4389_0_0j10 : SpanFeatureComponent (atomOwner ⟨4389,by decide⟩) 127 (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) (⟨450019727,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4389_valid endpointValue4390_valid endpointPass4389_10
theorem atomReplay4389 : Numerics.SpanFeatureBounds (atomOwner ⟨4389,by decide⟩) (atomSpan ⟨4389,by decide⟩) (atomLeft ⟨4389,by decide⟩) (atomRight ⟨4389,by decide⟩) := by
  have hs : atomSpan ⟨4389,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4389,by decide⟩ = (⟨1066700991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4389,by decide⟩ = (⟨450019727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4389_0_0j0
  · exact n4389_0_0j1
  · exact n4389_0_0j2
  · exact n4389_0_0j3
  · exact n4389_0_0j4
  · exact n4389_0_0j5
  · exact n4389_0_0j6
  · exact n4389_0_0j7
  · exact n4389_0_0j8
  · exact n4389_0_0j9
  · exact n4389_0_0j10
private theorem n4390_0_0j0 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t0
private theorem n4390_0_0j1 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t1
private theorem n4390_0_0j2 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t2
private theorem n4390_0_0j3 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t3
private theorem n4390_0_0j5 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t5
private theorem n4390_0_0j6 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4390_0_0v (fun _ => activeSpan127) n4390_0_0t6
private theorem n4390_0_0j7 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t7
private theorem n4390_0_0j8 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t8
private theorem n4390_0_0j9 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4390_0_0v (by simp) n4390_0_0t9
private theorem n4390_0_0j4 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4390_valid endpointValue4391_valid endpointPass4390_4
private theorem n4390_0_0j10 : SpanFeatureComponent (atomOwner ⟨4390,by decide⟩) 127 (⟨450019727,707788800,by decide,by decide⟩ : ℚ) (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4390_valid endpointValue4391_valid endpointPass4390_10
theorem atomReplay4390 : Numerics.SpanFeatureBounds (atomOwner ⟨4390,by decide⟩) (atomSpan ⟨4390,by decide⟩) (atomLeft ⟨4390,by decide⟩) (atomRight ⟨4390,by decide⟩) := by
  have hs : atomSpan ⟨4390,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4390,by decide⟩ = (⟨450019727,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4390,by decide⟩ = (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4390_0_0j0
  · exact n4390_0_0j1
  · exact n4390_0_0j2
  · exact n4390_0_0j3
  · exact n4390_0_0j4
  · exact n4390_0_0j5
  · exact n4390_0_0j6
  · exact n4390_0_0j7
  · exact n4390_0_0j8
  · exact n4390_0_0j9
  · exact n4390_0_0j10
private theorem n4391_0_0j0 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t0
private theorem n4391_0_0j1 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t1
private theorem n4391_0_0j2 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t2
private theorem n4391_0_0j3 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t3
private theorem n4391_0_0j5 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t5
private theorem n4391_0_0j6 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4391_0_0v (fun _ => activeSpan127) n4391_0_0t6
private theorem n4391_0_0j7 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t7
private theorem n4391_0_0j8 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t8
private theorem n4391_0_0j9 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4391_0_0v (by simp) n4391_0_0t9
private theorem n4391_0_0j4 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4391_valid endpointValue4392_valid endpointPass4391_4
private theorem n4391_0_0j10 : SpanFeatureComponent (atomOwner ⟨4391,by decide⟩) 127 (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) (⟨133342303,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4391_valid endpointValue4392_valid endpointPass4391_10
theorem atomReplay4391 : Numerics.SpanFeatureBounds (atomOwner ⟨4391,by decide⟩) (atomSpan ⟨4391,by decide⟩) (atomLeft ⟨4391,by decide⟩) (atomRight ⟨4391,by decide⟩) := by
  have hs : atomSpan ⟨4391,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4391,by decide⟩ = (⟨28801599427,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4391,by decide⟩ = (⟨133342303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4391_0_0j0
  · exact n4391_0_0j1
  · exact n4391_0_0j2
  · exact n4391_0_0j3
  · exact n4391_0_0j4
  · exact n4391_0_0j5
  · exact n4391_0_0j6
  · exact n4391_0_0j7
  · exact n4391_0_0j8
  · exact n4391_0_0j9
  · exact n4391_0_0j10
private theorem n4392_0_0j0 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t0
private theorem n4392_0_0j1 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t1
private theorem n4392_0_0j2 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t2
private theorem n4392_0_0j3 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t3
private theorem n4392_0_0j5 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t5
private theorem n4392_0_0j6 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4392_0_0v (fun _ => activeSpan127) n4392_0_0t6
private theorem n4392_0_0j7 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t7
private theorem n4392_0_0j8 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t8
private theorem n4392_0_0j9 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4392_0_0v (by simp) n4392_0_0t9
private theorem n4392_0_0j4 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4392_valid endpointValue4393_valid endpointPass4392_4
private theorem n4392_0_0j10 : SpanFeatureComponent (atomOwner ⟨4392,by decide⟩) 127 (⟨133342303,209715200,by decide,by decide⟩ : ℚ) (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4392_valid endpointValue4393_valid endpointPass4392_10
theorem atomReplay4392 : Numerics.SpanFeatureBounds (atomOwner ⟨4392,by decide⟩) (atomSpan ⟨4392,by decide⟩) (atomLeft ⟨4392,by decide⟩) (atomRight ⟨4392,by decide⟩) := by
  have hs : atomSpan ⟨4392,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4392,by decide⟩ = (⟨133342303,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4392,by decide⟩ = (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4392_0_0j0
  · exact n4392_0_0j1
  · exact n4392_0_0j2
  · exact n4392_0_0j3
  · exact n4392_0_0j4
  · exact n4392_0_0j5
  · exact n4392_0_0j6
  · exact n4392_0_0j7
  · exact n4392_0_0j8
  · exact n4392_0_0j9
  · exact n4392_0_0j10
private theorem n4393_0_0j0 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t0
private theorem n4393_0_0j1 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t1
private theorem n4393_0_0j2 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t2
private theorem n4393_0_0j3 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t3
private theorem n4393_0_0j5 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t5
private theorem n4393_0_0j6 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4393_0_0v (fun _ => activeSpan127) n4393_0_0t6
private theorem n4393_0_0j7 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t7
private theorem n4393_0_0j8 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t8
private theorem n4393_0_0j9 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4393_0_0v (by simp) n4393_0_0t9
private theorem n4393_0_0j4 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4393_valid endpointValue4394_valid endpointPass4393_4
private theorem n4393_0_0j10 : SpanFeatureComponent (atomOwner ⟨4393,by decide⟩) 127 (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) (⟨56255111,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4393_valid endpointValue4394_valid endpointPass4393_10
theorem atomReplay4393 : Numerics.SpanFeatureBounds (atomOwner ⟨4393,by decide⟩) (atomSpan ⟨4393,by decide⟩) (atomLeft ⟨4393,by decide⟩) (atomRight ⟨4393,by decide⟩) := by
  have hs : atomSpan ⟨4393,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4393,by decide⟩ = (⟨5760455317,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4393,by decide⟩ = (⟨56255111,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4393_0_0j0
  · exact n4393_0_0j1
  · exact n4393_0_0j2
  · exact n4393_0_0j3
  · exact n4393_0_0j4
  · exact n4393_0_0j5
  · exact n4393_0_0j6
  · exact n4393_0_0j7
  · exact n4393_0_0j8
  · exact n4393_0_0j9
  · exact n4393_0_0j10
private theorem n4394_0_0j0 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t0
private theorem n4394_0_0j1 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t1
private theorem n4394_0_0j2 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t2
private theorem n4394_0_0j3 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t3
private theorem n4394_0_0j5 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t5
private theorem n4394_0_0j6 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4394_0_0v (fun _ => activeSpan127) n4394_0_0t6
private theorem n4394_0_0j7 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t7
private theorem n4394_0_0j8 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t8
private theorem n4394_0_0j9 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4394_0_0v (by simp) n4394_0_0t9
private theorem n4394_0_0j4 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4394_valid endpointValue4395_valid endpointPass4394_4
private theorem n4394_0_0j10 : SpanFeatureComponent (atomOwner ⟨4394,by decide⟩) 127 (⟨56255111,88473600,by decide,by decide⟩ : ℚ) (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4394_valid endpointValue4395_valid endpointPass4394_10
theorem atomReplay4394 : Numerics.SpanFeatureBounds (atomOwner ⟨4394,by decide⟩) (atomSpan ⟨4394,by decide⟩) (atomLeft ⟨4394,by decide⟩) (atomRight ⟨4394,by decide⟩) := by
  have hs : atomSpan ⟨4394,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4394,by decide⟩ = (⟨56255111,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4394,by decide⟩ = (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4394_0_0j0
  · exact n4394_0_0j1
  · exact n4394_0_0j2
  · exact n4394_0_0j3
  · exact n4394_0_0j4
  · exact n4394_0_0j5
  · exact n4394_0_0j6
  · exact n4394_0_0j7
  · exact n4394_0_0j8
  · exact n4394_0_0j9
  · exact n4394_0_0j10
private theorem n4395_0_0j0 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t0
private theorem n4395_0_0j1 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t1
private theorem n4395_0_0j2 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t2
private theorem n4395_0_0j3 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t3
private theorem n4395_0_0j5 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t5
private theorem n4395_0_0j6 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4395_0_0v (fun _ => activeSpan127) n4395_0_0t6
private theorem n4395_0_0j7 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t7
private theorem n4395_0_0j8 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t8
private theorem n4395_0_0j9 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4395_0_0v (by simp) n4395_0_0t9
private theorem n4395_0_0j4 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4395_valid endpointValue4396_valid endpointPass4395_4
private theorem n4395_0_0j10 : SpanFeatureComponent (atomOwner ⟨4395,by decide⟩) 127 (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4395_valid endpointValue4396_valid endpointPass4395_10
theorem atomReplay4395 : Numerics.SpanFeatureBounds (atomOwner ⟨4395,by decide⟩) (atomSpan ⟨4395,by decide⟩) (atomLeft ⟨4395,by decide⟩) (atomRight ⟨4395,by decide⟩) := by
  have hs : atomSpan ⟨4395,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4395,by decide⟩ = (⟨1066776229,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4395,by decide⟩ = (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4395_0_0j0
  · exact n4395_0_0j1
  · exact n4395_0_0j2
  · exact n4395_0_0j3
  · exact n4395_0_0j4
  · exact n4395_0_0j5
  · exact n4395_0_0j6
  · exact n4395_0_0j7
  · exact n4395_0_0j8
  · exact n4395_0_0j9
  · exact n4395_0_0j10
private theorem n4396_0_0j0 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t0
private theorem n4396_0_0j1 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t1
private theorem n4396_0_0j2 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t2
private theorem n4396_0_0j3 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t3
private theorem n4396_0_0j5 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t5
private theorem n4396_0_0j6 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4396_0_0v (fun _ => activeSpan127) n4396_0_0t6
private theorem n4396_0_0j7 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t7
private theorem n4396_0_0j8 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t8
private theorem n4396_0_0j9 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4396_0_0v (by simp) n4396_0_0t9
private theorem n4396_0_0j4 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4396_valid endpointValue4397_valid endpointPass4396_4
private theorem n4396_0_0j10 : SpanFeatureComponent (atomOwner ⟨4396,by decide⟩) 127 (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4396_valid endpointValue4397_valid endpointPass4396_10
theorem atomReplay4396 : Numerics.SpanFeatureBounds (atomOwner ⟨4396,by decide⟩) (atomSpan ⟨4396,by decide⟩) (atomLeft ⟨4396,by decide⟩) (atomRight ⟨4396,by decide⟩) := by
  have hs : atomSpan ⟨4396,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4396,by decide⟩ = (⟨3600412579,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4396,by decide⟩ = (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4396_0_0j0
  · exact n4396_0_0j1
  · exact n4396_0_0j2
  · exact n4396_0_0j3
  · exact n4396_0_0j4
  · exact n4396_0_0j5
  · exact n4396_0_0j6
  · exact n4396_0_0j7
  · exact n4396_0_0j8
  · exact n4396_0_0j9
  · exact n4396_0_0j10
private theorem n4397_0_0j0 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t0
private theorem n4397_0_0j1 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t1
private theorem n4397_0_0j2 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t2
private theorem n4397_0_0j3 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t3
private theorem n4397_0_0j5 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t5
private theorem n4397_0_0j6 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4397_0_0v (fun _ => activeSpan127) n4397_0_0t6
private theorem n4397_0_0j7 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t7
private theorem n4397_0_0j8 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t8
private theorem n4397_0_0j9 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4397_0_0v (by simp) n4397_0_0t9
private theorem n4397_0_0j4 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4397_valid endpointValue4398_valid endpointPass4397_4
private theorem n4397_0_0j10 : SpanFeatureComponent (atomOwner ⟨4397,by decide⟩) 127 (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) (⟨666759,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4397_valid endpointValue4398_valid endpointPass4397_10
theorem atomReplay4397 : Numerics.SpanFeatureBounds (atomOwner ⟨4397,by decide⟩) (atomSpan ⟨4397,by decide⟩) (atomLeft ⟨4397,by decide⟩) (atomRight ⟨4397,by decide⟩) := by
  have hs : atomSpan ⟨4397,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4397,by decide⟩ = (⟨28803644173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4397,by decide⟩ = (⟨666759,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4397_0_0j0
  · exact n4397_0_0j1
  · exact n4397_0_0j2
  · exact n4397_0_0j3
  · exact n4397_0_0j4
  · exact n4397_0_0j5
  · exact n4397_0_0j6
  · exact n4397_0_0j7
  · exact n4397_0_0j8
  · exact n4397_0_0j9
  · exact n4397_0_0j10
private theorem n4398_0_0j0 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t0
private theorem n4398_0_0j1 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t1
private theorem n4398_0_0j2 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t2
private theorem n4398_0_0j3 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t3
private theorem n4398_0_0j5 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t5
private theorem n4398_0_0j6 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4398_0_0v (fun _ => activeSpan127) n4398_0_0t6
private theorem n4398_0_0j7 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t7
private theorem n4398_0_0j8 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t8
private theorem n4398_0_0j9 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4398_0_0v (by simp) n4398_0_0t9
private theorem n4398_0_0j4 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4398_valid endpointValue4399_valid endpointPass4398_4
private theorem n4398_0_0j10 : SpanFeatureComponent (atomOwner ⟨4398,by decide⟩) 127 (⟨666759,1048576,by decide,by decide⟩ : ℚ) (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4398_valid endpointValue4399_valid endpointPass4398_10
theorem atomReplay4398 : Numerics.SpanFeatureBounds (atomOwner ⟨4398,by decide⟩) (atomSpan ⟨4398,by decide⟩) (atomLeft ⟨4398,by decide⟩) (atomRight ⟨4398,by decide⟩) := by
  have hs : atomSpan ⟨4398,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4398,by decide⟩ = (⟨666759,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4398,by decide⟩ = (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4398_0_0j0
  · exact n4398_0_0j1
  · exact n4398_0_0j2
  · exact n4398_0_0j3
  · exact n4398_0_0j4
  · exact n4398_0_0j5
  · exact n4398_0_0j6
  · exact n4398_0_0j7
  · exact n4398_0_0j8
  · exact n4398_0_0j9
  · exact n4398_0_0j10
private theorem n4399_0_0j0 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t0
private theorem n4399_0_0j1 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t1
private theorem n4399_0_0j2 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t2
private theorem n4399_0_0j3 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t3
private theorem n4399_0_0j5 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t5
private theorem n4399_0_0j6 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4399_0_0v (fun _ => activeSpan127) n4399_0_0t6
private theorem n4399_0_0j7 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t7
private theorem n4399_0_0j8 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t8
private theorem n4399_0_0j9 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4399_0_0v (by simp) n4399_0_0t9
private theorem n4399_0_0j4 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4399_valid endpointValue4400_valid endpointPass4399_4
private theorem n4399_0_0j10 : SpanFeatureComponent (atomOwner ⟨4399,by decide⟩) 127 (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4399_valid endpointValue4400_valid endpointPass4399_10
theorem atomReplay4399 : Numerics.SpanFeatureBounds (atomOwner ⟨4399,by decide⟩) (atomSpan ⟨4399,by decide⟩) (atomLeft ⟨4399,by decide⟩) (atomRight ⟨4399,by decide⟩) := by
  have hs : atomSpan ⟨4399,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4399,by decide⟩ = (⟨28804334507,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4399,by decide⟩ = (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4399_0_0j0
  · exact n4399_0_0j1
  · exact n4399_0_0j2
  · exact n4399_0_0j3
  · exact n4399_0_0j4
  · exact n4399_0_0j5
  · exact n4399_0_0j6
  · exact n4399_0_0j7
  · exact n4399_0_0j8
  · exact n4399_0_0j9
  · exact n4399_0_0j10
private theorem n4400_0_0j0 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t0
private theorem n4400_0_0j1 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t1
private theorem n4400_0_0j2 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t2
private theorem n4400_0_0j3 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t3
private theorem n4400_0_0j5 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t5
private theorem n4400_0_0j6 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4400_0_0v (fun _ => activeSpan127) n4400_0_0t6
private theorem n4400_0_0j7 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t7
private theorem n4400_0_0j8 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t8
private theorem n4400_0_0j9 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4400_0_0v (by simp) n4400_0_0t9
private theorem n4400_0_0j4 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4400_valid endpointValue4401_valid endpointPass4400_4
private theorem n4400_0_0j10 : SpanFeatureComponent (atomOwner ⟨4400,by decide⟩) 127 (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4400_valid endpointValue4401_valid endpointPass4400_10
theorem atomReplay4400 : Numerics.SpanFeatureBounds (atomOwner ⟨4400,by decide⟩) (atomSpan ⟨4400,by decide⟩) (atomLeft ⟨4400,by decide⟩) (atomRight ⟨4400,by decide⟩) := by
  have hs : atomSpan ⟨4400,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4400,by decide⟩ = (⟨3600585161,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4400,by decide⟩ = (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4400_0_0j0
  · exact n4400_0_0j1
  · exact n4400_0_0j2
  · exact n4400_0_0j3
  · exact n4400_0_0j4
  · exact n4400_0_0j5
  · exact n4400_0_0j6
  · exact n4400_0_0j7
  · exact n4400_0_0j8
  · exact n4400_0_0j9
  · exact n4400_0_0j10
private theorem n4401_0_0j0 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t0
private theorem n4401_0_0j1 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t1
private theorem n4401_0_0j2 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t2
private theorem n4401_0_0j3 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t3
private theorem n4401_0_0j5 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t5
private theorem n4401_0_0j6 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4401_0_0v (fun _ => activeSpan127) n4401_0_0t6
private theorem n4401_0_0j7 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t7
private theorem n4401_0_0j8 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t8
private theorem n4401_0_0j9 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4401_0_0v (by simp) n4401_0_0t9
private theorem n4401_0_0j4 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4401_valid endpointValue4402_valid endpointPass4401_4
private theorem n4401_0_0j10 : SpanFeatureComponent (atomOwner ⟨4401,by decide⟩) 127 (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) (⟨7032563,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4401_valid endpointValue4402_valid endpointPass4401_10
theorem atomReplay4401 : Numerics.SpanFeatureBounds (atomOwner ⟨4401,by decide⟩) (atomSpan ⟨4401,by decide⟩) (atomLeft ⟨4401,by decide⟩) (atomRight ⟨4401,by decide⟩) := by
  have hs : atomSpan ⟨4401,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4401,by decide⟩ = (⟨1066852931,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4401,by decide⟩ = (⟨7032563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4401_0_0j0
  · exact n4401_0_0j1
  · exact n4401_0_0j2
  · exact n4401_0_0j3
  · exact n4401_0_0j4
  · exact n4401_0_0j5
  · exact n4401_0_0j6
  · exact n4401_0_0j7
  · exact n4401_0_0j8
  · exact n4401_0_0j9
  · exact n4401_0_0j10
private theorem n4402_0_0j0 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t0
private theorem n4402_0_0j1 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t1
private theorem n4402_0_0j2 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t2
private theorem n4402_0_0j3 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t3
private theorem n4402_0_0j5 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t5
private theorem n4402_0_0j6 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4402_0_0v (fun _ => activeSpan127) n4402_0_0t6
private theorem n4402_0_0j7 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t7
private theorem n4402_0_0j8 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t8
private theorem n4402_0_0j9 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4402_0_0v (by simp) n4402_0_0t9
private theorem n4402_0_0j4 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4402_valid endpointValue4403_valid endpointPass4402_4
private theorem n4402_0_0j10 : SpanFeatureComponent (atomOwner ⟨4402,by decide⟩) 127 (⟨7032563,11059200,by decide,by decide⟩ : ℚ) (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4402_valid endpointValue4403_valid endpointPass4402_10
theorem atomReplay4402 : Numerics.SpanFeatureBounds (atomOwner ⟨4402,by decide⟩) (atomSpan ⟨4402,by decide⟩) (atomLeft ⟨4402,by decide⟩) (atomRight ⟨4402,by decide⟩) := by
  have hs : atomSpan ⟨4402,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4402,by decide⟩ = (⟨7032563,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4402,by decide⟩ = (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4402_0_0j0
  · exact n4402_0_0j1
  · exact n4402_0_0j2
  · exact n4402_0_0j3
  · exact n4402_0_0j4
  · exact n4402_0_0j5
  · exact n4402_0_0j6
  · exact n4402_0_0j7
  · exact n4402_0_0j8
  · exact n4402_0_0j9
  · exact n4402_0_0j10
private theorem n4403_0_0j0 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t0
private theorem n4403_0_0j1 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t1
private theorem n4403_0_0j2 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t2
private theorem n4403_0_0j3 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t3
private theorem n4403_0_0j5 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t5
private theorem n4403_0_0j6 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4403_0_0v (fun _ => activeSpan127) n4403_0_0t6
private theorem n4403_0_0j7 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t7
private theorem n4403_0_0j8 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t8
private theorem n4403_0_0j9 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4403_0_0v (by simp) n4403_0_0t9
private theorem n4403_0_0j4 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4403_valid endpointValue4404_valid endpointPass4403_4
private theorem n4403_0_0j10 : SpanFeatureComponent (atomOwner ⟨4403,by decide⟩) 127 (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) (⟨133361477,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4403_valid endpointValue4404_valid endpointPass4403_10
theorem atomReplay4403 : Numerics.SpanFeatureBounds (atomOwner ⟨4403,by decide⟩) (atomSpan ⟨4403,by decide⟩) (atomLeft ⟨4403,by decide⟩) (atomRight ⟨4403,by decide⟩) := by
  have hs : atomSpan ⟨4403,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4403,by decide⟩ = (⟨5761145603,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4403,by decide⟩ = (⟨133361477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4403_0_0j0
  · exact n4403_0_0j1
  · exact n4403_0_0j2
  · exact n4403_0_0j3
  · exact n4403_0_0j4
  · exact n4403_0_0j5
  · exact n4403_0_0j6
  · exact n4403_0_0j7
  · exact n4403_0_0j8
  · exact n4403_0_0j9
  · exact n4403_0_0j10
private theorem n4404_0_0j0 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t0
private theorem n4404_0_0j1 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t1
private theorem n4404_0_0j2 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t2
private theorem n4404_0_0j3 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t3
private theorem n4404_0_0j5 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t5
private theorem n4404_0_0j6 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4404_0_0v (fun _ => activeSpan127) n4404_0_0t6
private theorem n4404_0_0j7 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t7
private theorem n4404_0_0j8 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t8
private theorem n4404_0_0j9 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4404_0_0v (by simp) n4404_0_0t9
private theorem n4404_0_0j4 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4404_valid endpointValue4405_valid endpointPass4404_4
private theorem n4404_0_0j10 : SpanFeatureComponent (atomOwner ⟨4404,by decide⟩) 127 (⟨133361477,209715200,by decide,by decide⟩ : ℚ) (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4404_valid endpointValue4405_valid endpointPass4404_10
theorem atomReplay4404 : Numerics.SpanFeatureBounds (atomOwner ⟨4404,by decide⟩) (atomSpan ⟨4404,by decide⟩) (atomLeft ⟨4404,by decide⟩) (atomRight ⟨4404,by decide⟩) := by
  have hs : atomSpan ⟨4404,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4404,by decide⟩ = (⟨133361477,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4404,by decide⟩ = (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4404_0_0j0
  · exact n4404_0_0j1
  · exact n4404_0_0j2
  · exact n4404_0_0j3
  · exact n4404_0_0j4
  · exact n4404_0_0j5
  · exact n4404_0_0j6
  · exact n4404_0_0j7
  · exact n4404_0_0j8
  · exact n4404_0_0j9
  · exact n4404_0_0j10
private theorem n4405_0_0j0 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t0
private theorem n4405_0_0j1 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t1
private theorem n4405_0_0j2 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t2
private theorem n4405_0_0j3 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t3
private theorem n4405_0_0j5 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t5
private theorem n4405_0_0j6 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4405_0_0v (fun _ => activeSpan127) n4405_0_0t6
private theorem n4405_0_0j7 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t7
private theorem n4405_0_0j8 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t8
private theorem n4405_0_0j9 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4405_0_0v (by simp) n4405_0_0t9
private theorem n4405_0_0j4 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4405_valid endpointValue4406_valid endpointPass4405_4
private theorem n4405_0_0j10 : SpanFeatureComponent (atomOwner ⟨4405,by decide⟩) 127 (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) (⟨450106003,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4405_valid endpointValue4406_valid endpointPass4405_10
theorem atomReplay4405 : Numerics.SpanFeatureBounds (atomOwner ⟨4405,by decide⟩) (atomSpan ⟨4405,by decide⟩) (atomLeft ⟨4405,by decide⟩) (atomRight ⟨4405,by decide⟩) := by
  have hs : atomSpan ⟨4405,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4405,by decide⟩ = (⟨28806431093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4405,by decide⟩ = (⟨450106003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4405_0_0j0
  · exact n4405_0_0j1
  · exact n4405_0_0j2
  · exact n4405_0_0j3
  · exact n4405_0_0j4
  · exact n4405_0_0j5
  · exact n4405_0_0j6
  · exact n4405_0_0j7
  · exact n4405_0_0j8
  · exact n4405_0_0j9
  · exact n4405_0_0j10
private theorem n4406_0_0j0 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t0
private theorem n4406_0_0j1 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t1
private theorem n4406_0_0j2 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t2
private theorem n4406_0_0j3 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t3
private theorem n4406_0_0j5 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t5
private theorem n4406_0_0j6 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4406_0_0v (fun _ => activeSpan127) n4406_0_0t6
private theorem n4406_0_0j7 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t7
private theorem n4406_0_0j8 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t8
private theorem n4406_0_0j9 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4406_0_0v (by simp) n4406_0_0t9
private theorem n4406_0_0j4 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4406_valid endpointValue4407_valid endpointPass4406_4
private theorem n4406_0_0j10 : SpanFeatureComponent (atomOwner ⟨4406,by decide⟩) 127 (⟨450106003,707788800,by decide,by decide⟩ : ℚ) (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4406_valid endpointValue4407_valid endpointPass4406_10
theorem atomReplay4406 : Numerics.SpanFeatureBounds (atomOwner ⟨4406,by decide⟩) (atomSpan ⟨4406,by decide⟩) (atomLeft ⟨4406,by decide⟩) (atomRight ⟨4406,by decide⟩) := by
  have hs : atomSpan ⟨4406,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4406,by decide⟩ = (⟨450106003,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4406,by decide⟩ = (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4406_0_0j0
  · exact n4406_0_0j1
  · exact n4406_0_0j2
  · exact n4406_0_0j3
  · exact n4406_0_0j4
  · exact n4406_0_0j5
  · exact n4406_0_0j6
  · exact n4406_0_0j7
  · exact n4406_0_0j8
  · exact n4406_0_0j9
  · exact n4406_0_0j10
private theorem n4407_0_0j0 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t0
private theorem n4407_0_0j1 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t1
private theorem n4407_0_0j2 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t2
private theorem n4407_0_0j3 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t3
private theorem n4407_0_0j5 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t5
private theorem n4407_0_0j6 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4407_0_0v (fun _ => activeSpan127) n4407_0_0t6
private theorem n4407_0_0j7 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t7
private theorem n4407_0_0j8 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t8
private theorem n4407_0_0j9 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4407_0_0v (by simp) n4407_0_0t9
private theorem n4407_0_0j4 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4407_valid endpointValue4408_valid endpointPass4407_4
private theorem n4407_0_0j10 : SpanFeatureComponent (atomOwner ⟨4407,by decide⟩) 127 (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4407_valid endpointValue4408_valid endpointPass4407_10
theorem atomReplay4407 : Numerics.SpanFeatureBounds (atomOwner ⟨4407,by decide⟩) (atomSpan ⟨4407,by decide⟩) (atomLeft ⟨4407,by decide⟩) (atomRight ⟨4407,by decide⟩) := by
  have hs : atomSpan ⟨4407,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4407,by decide⟩ = (⟨1066931049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4407,by decide⟩ = (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4407_0_0j0
  · exact n4407_0_0j1
  · exact n4407_0_0j2
  · exact n4407_0_0j3
  · exact n4407_0_0j4
  · exact n4407_0_0j5
  · exact n4407_0_0j6
  · exact n4407_0_0j7
  · exact n4407_0_0j8
  · exact n4407_0_0j9
  · exact n4407_0_0j10
private theorem n4408_0_0j0 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t0
private theorem n4408_0_0j1 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t1
private theorem n4408_0_0j2 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t2
private theorem n4408_0_0j3 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t3
private theorem n4408_0_0j5 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t5
private theorem n4408_0_0j6 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4408_0_0v (fun _ => activeSpan127) n4408_0_0t6
private theorem n4408_0_0j7 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t7
private theorem n4408_0_0j8 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t8
private theorem n4408_0_0j9 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4408_0_0v (by simp) n4408_0_0t9
private theorem n4408_0_0j4 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4408_valid endpointValue4409_valid endpointPass4408_4
private theorem n4408_0_0j10 : SpanFeatureComponent (atomOwner ⟨4408,by decide⟩) 127 (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4408_valid endpointValue4409_valid endpointPass4408_10
theorem atomReplay4408 : Numerics.SpanFeatureBounds (atomOwner ⟨4408,by decide⟩) (atomSpan ⟨4408,by decide⟩) (atomLeft ⟨4408,by decide⟩) (atomRight ⟨4408,by decide⟩) := by
  have hs : atomSpan ⟨4408,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4408,by decide⟩ = (⟨720187337,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4408,by decide⟩ = (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4408_0_0j0
  · exact n4408_0_0j1
  · exact n4408_0_0j2
  · exact n4408_0_0j3
  · exact n4408_0_0j4
  · exact n4408_0_0j5
  · exact n4408_0_0j6
  · exact n4408_0_0j7
  · exact n4408_0_0j8
  · exact n4408_0_0j9
  · exact n4408_0_0j10
private theorem n4409_0_0j0 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t0
private theorem n4409_0_0j1 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t1
private theorem n4409_0_0j2 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t2
private theorem n4409_0_0j3 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t3
private theorem n4409_0_0j5 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t5
private theorem n4409_0_0j6 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4409_0_0v (fun _ => activeSpan127) n4409_0_0t6
private theorem n4409_0_0j7 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t7
private theorem n4409_0_0j8 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t8
private theorem n4409_0_0j9 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4409_0_0v (by simp) n4409_0_0t9
private theorem n4409_0_0j4 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4409_valid endpointValue4410_valid endpointPass4409_4
private theorem n4409_0_0j10 : SpanFeatureComponent (atomOwner ⟨4409,by decide⟩) 127 (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) (⟨2083927,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4409_valid endpointValue4410_valid endpointPass4409_10
theorem atomReplay4409 : Numerics.SpanFeatureBounds (atomOwner ⟨4409,by decide⟩) (atomSpan ⟨4409,by decide⟩) (atomLeft ⟨4409,by decide⟩) (atomRight ⟨4409,by decide⟩) := by
  have hs : atomSpan ⟨4409,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4409,by decide⟩ = (⟨28807849657,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4409,by decide⟩ = (⟨2083927,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4409_0_0j0
  · exact n4409_0_0j1
  · exact n4409_0_0j2
  · exact n4409_0_0j3
  · exact n4409_0_0j4
  · exact n4409_0_0j5
  · exact n4409_0_0j6
  · exact n4409_0_0j7
  · exact n4409_0_0j8
  · exact n4409_0_0j9
  · exact n4409_0_0j10
private theorem n4410_0_0j0 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t0
private theorem n4410_0_0j1 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t1
private theorem n4410_0_0j2 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t2
private theorem n4410_0_0j3 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t3
private theorem n4410_0_0j5 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t5
private theorem n4410_0_0j6 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4410_0_0v (fun _ => activeSpan127) n4410_0_0t6
private theorem n4410_0_0j7 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t7
private theorem n4410_0_0j8 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t8
private theorem n4410_0_0j9 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4410_0_0v (by simp) n4410_0_0t9
private theorem n4410_0_0j4 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4410_valid endpointValue4411_valid endpointPass4410_4
private theorem n4410_0_0j10 : SpanFeatureComponent (atomOwner ⟨4410,by decide⟩) 127 (⟨2083927,3276800,by decide,by decide⟩ : ℚ) (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4410_valid endpointValue4411_valid endpointPass4410_10
theorem atomReplay4410 : Numerics.SpanFeatureBounds (atomOwner ⟨4410,by decide⟩) (atomSpan ⟨4410,by decide⟩) (atomLeft ⟨4410,by decide⟩) (atomRight ⟨4410,by decide⟩) := by
  have hs : atomSpan ⟨4410,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4410,by decide⟩ = (⟨2083927,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4410,by decide⟩ = (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4410_0_0j0
  · exact n4410_0_0j1
  · exact n4410_0_0j2
  · exact n4410_0_0j3
  · exact n4410_0_0j4
  · exact n4410_0_0j5
  · exact n4410_0_0j6
  · exact n4410_0_0j7
  · exact n4410_0_0j8
  · exact n4410_0_0j9
  · exact n4410_0_0j10
private theorem n4411_0_0j0 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t0
private theorem n4411_0_0j1 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t1
private theorem n4411_0_0j2 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t2
private theorem n4411_0_0j3 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t3
private theorem n4411_0_0j5 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t5
private theorem n4411_0_0j6 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4411_0_0v (fun _ => activeSpan127) n4411_0_0t6
private theorem n4411_0_0j7 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t7
private theorem n4411_0_0j8 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t8
private theorem n4411_0_0j9 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4411_0_0v (by simp) n4411_0_0t9
private theorem n4411_0_0j4 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4411_valid endpointValue4412_valid endpointPass4411_4
private theorem n4411_0_0j10 : SpanFeatureComponent (atomOwner ⟨4411,by decide⟩) 127 (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4411_valid endpointValue4412_valid endpointPass4411_10
theorem atomReplay4411 : Numerics.SpanFeatureBounds (atomOwner ⟨4411,by decide⟩) (atomSpan ⟨4411,by decide⟩) (atomLeft ⟨4411,by decide⟩) (atomRight ⟨4411,by decide⟩) := by
  have hs : atomSpan ⟨4411,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4411,by decide⟩ = (⟨28808565047,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4411,by decide⟩ = (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4411_0_0j0
  · exact n4411_0_0j1
  · exact n4411_0_0j2
  · exact n4411_0_0j3
  · exact n4411_0_0j4
  · exact n4411_0_0j5
  · exact n4411_0_0j6
  · exact n4411_0_0j7
  · exact n4411_0_0j8
  · exact n4411_0_0j9
  · exact n4411_0_0j10
private theorem n4412_0_0j0 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t0
private theorem n4412_0_0j1 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t1
private theorem n4412_0_0j2 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t2
private theorem n4412_0_0j3 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t3
private theorem n4412_0_0j5 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t5
private theorem n4412_0_0j6 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4412_0_0v (fun _ => activeSpan127) n4412_0_0t6
private theorem n4412_0_0j7 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t7
private theorem n4412_0_0j8 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t8
private theorem n4412_0_0j9 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4412_0_0v (by simp) n4412_0_0t9
private theorem n4412_0_0j4 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4412_valid endpointValue4413_valid endpointPass4412_4
private theorem n4412_0_0j10 : SpanFeatureComponent (atomOwner ⟨4412,by decide⟩) 127 (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) (⟨213402107,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4412_valid endpointValue4413_valid endpointPass4412_10
theorem atomReplay4412 : Numerics.SpanFeatureBounds (atomOwner ⟨4412,by decide⟩) (atomSpan ⟨4412,by decide⟩) (atomLeft ⟨4412,by decide⟩) (atomRight ⟨4412,by decide⟩) := by
  have hs : atomSpan ⟨4412,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4412,by decide⟩ = (⟨3601115531,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4412,by decide⟩ = (⟨213402107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4412_0_0j0
  · exact n4412_0_0j1
  · exact n4412_0_0j2
  · exact n4412_0_0j3
  · exact n4412_0_0j4
  · exact n4412_0_0j5
  · exact n4412_0_0j6
  · exact n4412_0_0j7
  · exact n4412_0_0j8
  · exact n4412_0_0j9
  · exact n4412_0_0j10
private theorem n4413_0_0j0 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t0
private theorem n4413_0_0j1 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t1
private theorem n4413_0_0j2 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t2
private theorem n4413_0_0j3 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t3
private theorem n4413_0_0j5 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t5
private theorem n4413_0_0j6 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4413_0_0v (fun _ => activeSpan127) n4413_0_0t6
private theorem n4413_0_0j7 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t7
private theorem n4413_0_0j8 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t8
private theorem n4413_0_0j9 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4413_0_0v (by simp) n4413_0_0t9
private theorem n4413_0_0j4 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4413_valid endpointValue4414_valid endpointPass4413_4
private theorem n4413_0_0j10 : SpanFeatureComponent (atomOwner ⟨4413,by decide⟩) 127 (⟨213402107,335544320,by decide,by decide⟩ : ℚ) (⟨450150713,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4413_valid endpointValue4414_valid endpointPass4413_10
theorem atomReplay4413 : Numerics.SpanFeatureBounds (atomOwner ⟨4413,by decide⟩) (atomSpan ⟨4413,by decide⟩) (atomLeft ⟨4413,by decide⟩) (atomRight ⟨4413,by decide⟩) := by
  have hs : atomSpan ⟨4413,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4413,by decide⟩ = (⟨213402107,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4413,by decide⟩ = (⟨450150713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4413_0_0j0
  · exact n4413_0_0j1
  · exact n4413_0_0j2
  · exact n4413_0_0j3
  · exact n4413_0_0j4
  · exact n4413_0_0j5
  · exact n4413_0_0j6
  · exact n4413_0_0j7
  · exact n4413_0_0j8
  · exact n4413_0_0j9
  · exact n4413_0_0j10
private theorem n4414_0_0j0 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t0
private theorem n4414_0_0j1 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t1
private theorem n4414_0_0j2 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t2
private theorem n4414_0_0j3 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t3
private theorem n4414_0_0j5 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t5
private theorem n4414_0_0j6 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4414_0_0v (fun _ => activeSpan127) n4414_0_0t6
private theorem n4414_0_0j7 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t7
private theorem n4414_0_0j8 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t8
private theorem n4414_0_0j9 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4414_0_0v (by simp) n4414_0_0t9
private theorem n4414_0_0j4 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4414_valid endpointValue4415_valid endpointPass4414_4
private theorem n4414_0_0j10 : SpanFeatureComponent (atomOwner ⟨4414,by decide⟩) 127 (⟨450150713,707788800,by decide,by decide⟩ : ℚ) (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4414_valid endpointValue4415_valid endpointPass4414_10
theorem atomReplay4414 : Numerics.SpanFeatureBounds (atomOwner ⟨4414,by decide⟩) (atomSpan ⟨4414,by decide⟩) (atomLeft ⟨4414,by decide⟩) (atomRight ⟨4414,by decide⟩) := by
  have hs : atomSpan ⟨4414,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4414,by decide⟩ = (⟨450150713,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4414,by decide⟩ = (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4414_0_0j0
  · exact n4414_0_0j1
  · exact n4414_0_0j2
  · exact n4414_0_0j3
  · exact n4414_0_0j4
  · exact n4414_0_0j5
  · exact n4414_0_0j6
  · exact n4414_0_0j7
  · exact n4414_0_0j8
  · exact n4414_0_0j9
  · exact n4414_0_0j10
private theorem n4415_0_0j0 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t0
private theorem n4415_0_0j1 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t1
private theorem n4415_0_0j2 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t2
private theorem n4415_0_0j3 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t3
private theorem n4415_0_0j5 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t5
private theorem n4415_0_0j6 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4415_0_0v (fun _ => activeSpan127) n4415_0_0t6
private theorem n4415_0_0j7 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t7
private theorem n4415_0_0j8 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t8
private theorem n4415_0_0j9 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4415_0_0v (by simp) n4415_0_0t9
private theorem n4415_0_0j4 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4415_valid endpointValue4416_valid endpointPass4415_4
private theorem n4415_0_0j10 : SpanFeatureComponent (atomOwner ⟨4415,by decide⟩) 127 (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) (⟨133381347,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4415_valid endpointValue4416_valid endpointPass4415_10
theorem atomReplay4415 : Numerics.SpanFeatureBounds (atomOwner ⟨4415,by decide⟩) (atomSpan ⟨4415,by decide⟩) (atomLeft ⟨4415,by decide⟩) (atomRight ⟨4415,by decide⟩) := by
  have hs : atomSpan ⟨4415,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4415,by decide⟩ = (⟨28810007803,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4415,by decide⟩ = (⟨133381347,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4415_0_0j0
  · exact n4415_0_0j1
  · exact n4415_0_0j2
  · exact n4415_0_0j3
  · exact n4415_0_0j4
  · exact n4415_0_0j5
  · exact n4415_0_0j6
  · exact n4415_0_0j7
  · exact n4415_0_0j8
  · exact n4415_0_0j9
  · exact n4415_0_0j10

theorem replayPart137 : CoversIndices AtomReplayed 4384 4416 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4384 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4384
  · intro h
    exact atomReplay4385
  · intro h
    exact atomReplay4386
  · intro h
    exact atomReplay4387
  · intro h
    exact atomReplay4388
  · intro h
    exact atomReplay4389
  · intro h
    exact atomReplay4390
  · intro h
    exact atomReplay4391
  · intro h
    exact atomReplay4392
  · intro h
    exact atomReplay4393
  · intro h
    exact atomReplay4394
  · intro h
    exact atomReplay4395
  · intro h
    exact atomReplay4396
  · intro h
    exact atomReplay4397
  · intro h
    exact atomReplay4398
  · intro h
    exact atomReplay4399
  · intro h
    exact atomReplay4400
  · intro h
    exact atomReplay4401
  · intro h
    exact atomReplay4402
  · intro h
    exact atomReplay4403
  · intro h
    exact atomReplay4404
  · intro h
    exact atomReplay4405
  · intro h
    exact atomReplay4406
  · intro h
    exact atomReplay4407
  · intro h
    exact atomReplay4408
  · intro h
    exact atomReplay4409
  · intro h
    exact atomReplay4410
  · intro h
    exact atomReplay4411
  · intro h
    exact atomReplay4412
  · intro h
    exact atomReplay4413
  · intro h
    exact atomReplay4414
  · intro h
    exact atomReplay4415
end Frankl.CertificateFeature
