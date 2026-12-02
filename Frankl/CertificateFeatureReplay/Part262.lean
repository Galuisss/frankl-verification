import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part262
import Frankl.CertificateFeatureReplay.Part260
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8384_0_0j0 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t0
private theorem n8384_0_0j1 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t1
private theorem n8384_0_0j2 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t2
private theorem n8384_0_0j3 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t3
private theorem n8384_0_0j5 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t5
private theorem n8384_0_0j6 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8384_0_0v (fun _ => activeSpan133) n8384_0_0t6
private theorem n8384_0_0j7 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t7
private theorem n8384_0_0j8 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t8
private theorem n8384_0_0j9 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8384_0_0v (by simp) n8384_0_0t9
private theorem n8384_0_0j4 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8384_valid endpointValue8385_valid endpointPass8384_4
private theorem n8384_0_0j10 : SpanFeatureComponent (atomOwner ⟨8384,by decide⟩) 133 (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8384_valid endpointValue8385_valid endpointPass8384_10
theorem atomReplay8384 : Numerics.SpanFeatureBounds (atomOwner ⟨8384,by decide⟩) (atomSpan ⟨8384,by decide⟩) (atomLeft ⟨8384,by decide⟩) (atomRight ⟨8384,by decide⟩) := by
  have hs : atomSpan ⟨8384,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8384,by decide⟩ = (⟨30293219843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8384,by decide⟩ = (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8384_0_0j0
  · exact n8384_0_0j1
  · exact n8384_0_0j2
  · exact n8384_0_0j3
  · exact n8384_0_0j4
  · exact n8384_0_0j5
  · exact n8384_0_0j6
  · exact n8384_0_0j7
  · exact n8384_0_0j8
  · exact n8384_0_0j9
  · exact n8384_0_0j10
private theorem n8385_0_0j0 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t0
private theorem n8385_0_0j1 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t1
private theorem n8385_0_0j2 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t2
private theorem n8385_0_0j3 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t3
private theorem n8385_0_0j5 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t5
private theorem n8385_0_0j6 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8385_0_0v (fun _ => activeSpan133) n8385_0_0t6
private theorem n8385_0_0j7 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t7
private theorem n8385_0_0j8 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t8
private theorem n8385_0_0j9 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8385_0_0v (by simp) n8385_0_0t9
private theorem n8385_0_0j4 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8385_valid endpointValue8386_valid endpointPass8385_4
private theorem n8385_0_0j10 : SpanFeatureComponent (atomOwner ⟨8385,by decide⟩) 133 (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8385_valid endpointValue8386_valid endpointPass8385_10
theorem atomReplay8385 : Numerics.SpanFeatureBounds (atomOwner ⟨8385,by decide⟩) (atomSpan ⟨8385,by decide⟩) (atomLeft ⟨8385,by decide⟩) (atomRight ⟨8385,by decide⟩) := by
  have hs : atomSpan ⟨8385,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8385,by decide⟩ = (⟨3786701093,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8385,by decide⟩ = (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8385_0_0j0
  · exact n8385_0_0j1
  · exact n8385_0_0j2
  · exact n8385_0_0j3
  · exact n8385_0_0j4
  · exact n8385_0_0j5
  · exact n8385_0_0j6
  · exact n8385_0_0j7
  · exact n8385_0_0j8
  · exact n8385_0_0j9
  · exact n8385_0_0j10
private theorem n8386_0_0j0 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t0
private theorem n8386_0_0j1 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t1
private theorem n8386_0_0j2 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t2
private theorem n8386_0_0j3 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t3
private theorem n8386_0_0j5 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t5
private theorem n8386_0_0j6 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8386_0_0v (fun _ => activeSpan133) n8386_0_0t6
private theorem n8386_0_0j7 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t7
private theorem n8386_0_0j8 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t8
private theorem n8386_0_0j9 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8386_0_0v (by simp) n8386_0_0t9
private theorem n8386_0_0j4 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8386_valid endpointValue8387_valid endpointPass8386_4
private theorem n8386_0_0j10 : SpanFeatureComponent (atomOwner ⟨8386,by decide⟩) 133 (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) (⟨59168719,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8386_valid endpointValue8387_valid endpointPass8386_10
theorem atomReplay8386 : Numerics.SpanFeatureBounds (atomOwner ⟨8386,by decide⟩) (atomSpan ⟨8386,by decide⟩) (atomLeft ⟨8386,by decide⟩) (atomRight ⟨8386,by decide⟩) := by
  have hs : atomSpan ⟨8386,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8386,by decide⟩ = (⟨1121999883,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8386,by decide⟩ = (⟨59168719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8386_0_0j0
  · exact n8386_0_0j1
  · exact n8386_0_0j2
  · exact n8386_0_0j3
  · exact n8386_0_0j4
  · exact n8386_0_0j5
  · exact n8386_0_0j6
  · exact n8386_0_0j7
  · exact n8386_0_0j8
  · exact n8386_0_0j9
  · exact n8386_0_0j10
private theorem n8387_0_0j0 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t0
private theorem n8387_0_0j1 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t1
private theorem n8387_0_0j2 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t2
private theorem n8387_0_0j3 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t3
private theorem n8387_0_0j5 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t5
private theorem n8387_0_0j6 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8387_0_0v (fun _ => activeSpan133) n8387_0_0t6
private theorem n8387_0_0j7 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t7
private theorem n8387_0_0j8 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t8
private theorem n8387_0_0j9 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8387_0_0v (by simp) n8387_0_0t9
private theorem n8387_0_0j4 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8387_valid endpointValue8388_valid endpointPass8387_4
private theorem n8387_0_0j10 : SpanFeatureComponent (atomOwner ⟨8387,by decide⟩) 133 (⟨59168719,88473600,by decide,by decide⟩ : ℚ) (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8387_valid endpointValue8388_valid endpointPass8387_10
theorem atomReplay8387 : Numerics.SpanFeatureBounds (atomOwner ⟨8387,by decide⟩) (atomSpan ⟨8387,by decide⟩) (atomLeft ⟨8387,by decide⟩) (atomRight ⟨8387,by decide⟩) := by
  have hs : atomSpan ⟨8387,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8387,by decide⟩ = (⟨59168719,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8387,by decide⟩ = (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8387_0_0j0
  · exact n8387_0_0j1
  · exact n8387_0_0j2
  · exact n8387_0_0j3
  · exact n8387_0_0j4
  · exact n8387_0_0j5
  · exact n8387_0_0j6
  · exact n8387_0_0j7
  · exact n8387_0_0j8
  · exact n8387_0_0j9
  · exact n8387_0_0j10
private theorem n8388_0_0j0 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t0
private theorem n8388_0_0j1 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t1
private theorem n8388_0_0j2 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t2
private theorem n8388_0_0j3 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t3
private theorem n8388_0_0j5 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t5
private theorem n8388_0_0j6 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8388_0_0v (fun _ => activeSpan133) n8388_0_0t6
private theorem n8388_0_0j7 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t7
private theorem n8388_0_0j8 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t8
private theorem n8388_0_0j9 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8388_0_0v (by simp) n8388_0_0t9
private theorem n8388_0_0j4 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8388_valid endpointValue8389_valid endpointPass8388_4
private theorem n8388_0_0j10 : SpanFeatureComponent (atomOwner ⟨8388,by decide⟩) 133 (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) (⟨140255353,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8388_valid endpointValue8389_valid endpointPass8388_10
theorem atomReplay8388 : Numerics.SpanFeatureBounds (atomOwner ⟨8388,by decide⟩) (atomSpan ⟨8388,by decide⟩) (atomLeft ⟨8388,by decide⟩) (atomRight ⟨8388,by decide⟩) := by
  have hs : atomSpan ⟨8388,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8388,by decide⟩ = (⟨30294770599,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8388,by decide⟩ = (⟨140255353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8388_0_0j0
  · exact n8388_0_0j1
  · exact n8388_0_0j2
  · exact n8388_0_0j3
  · exact n8388_0_0j4
  · exact n8388_0_0j5
  · exact n8388_0_0j6
  · exact n8388_0_0j7
  · exact n8388_0_0j8
  · exact n8388_0_0j9
  · exact n8388_0_0j10
private theorem n8389_0_0j0 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t0
private theorem n8389_0_0j1 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t1
private theorem n8389_0_0j2 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t2
private theorem n8389_0_0j3 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t3
private theorem n8389_0_0j5 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t5
private theorem n8389_0_0j6 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8389_0_0v (fun _ => activeSpan133) n8389_0_0t6
private theorem n8389_0_0j7 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t7
private theorem n8389_0_0j8 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t8
private theorem n8389_0_0j9 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8389_0_0v (by simp) n8389_0_0t9
private theorem n8389_0_0j4 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8389_valid endpointValue8390_valid endpointPass8389_4
private theorem n8389_0_0j10 : SpanFeatureComponent (atomOwner ⟨8389,by decide⟩) 133 (⟨140255353,209715200,by decide,by decide⟩ : ℚ) (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8389_valid endpointValue8390_valid endpointPass8389_10
theorem atomReplay8389 : Numerics.SpanFeatureBounds (atomOwner ⟨8389,by decide⟩) (atomSpan ⟨8389,by decide⟩) (atomLeft ⟨8389,by decide⟩) (atomRight ⟨8389,by decide⟩) := by
  have hs : atomSpan ⟨8389,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8389,by decide⟩ = (⟨140255353,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8389,by decide⟩ = (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8389_0_0j0
  · exact n8389_0_0j1
  · exact n8389_0_0j2
  · exact n8389_0_0j3
  · exact n8389_0_0j4
  · exact n8389_0_0j5
  · exact n8389_0_0j6
  · exact n8389_0_0j7
  · exact n8389_0_0j8
  · exact n8389_0_0j9
  · exact n8389_0_0j10
private theorem n8390_0_0j0 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t0
private theorem n8390_0_0j1 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t1
private theorem n8390_0_0j2 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t2
private theorem n8390_0_0j3 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t3
private theorem n8390_0_0j5 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t5
private theorem n8390_0_0j6 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8390_0_0v (fun _ => activeSpan133) n8390_0_0t6
private theorem n8390_0_0j7 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t7
private theorem n8390_0_0j8 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t8
private theorem n8390_0_0j9 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8390_0_0v (by simp) n8390_0_0t9
private theorem n8390_0_0j4 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8390_valid endpointValue8391_valid endpointPass8390_4
private theorem n8390_0_0j10 : SpanFeatureComponent (atomOwner ⟨8390,by decide⟩) 133 (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) (⟨473373829,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8390_valid endpointValue8391_valid endpointPass8390_10
theorem atomReplay8390 : Numerics.SpanFeatureBounds (atomOwner ⟨8390,by decide⟩) (atomSpan ⟨8390,by decide⟩) (atomLeft ⟨8390,by decide⟩) (atomRight ⟨8390,by decide⟩) := by
  have hs : atomSpan ⟨8390,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8390,by decide⟩ = (⟨30295541069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8390,by decide⟩ = (⟨473373829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8390_0_0j0
  · exact n8390_0_0j1
  · exact n8390_0_0j2
  · exact n8390_0_0j3
  · exact n8390_0_0j4
  · exact n8390_0_0j5
  · exact n8390_0_0j6
  · exact n8390_0_0j7
  · exact n8390_0_0j8
  · exact n8390_0_0j9
  · exact n8390_0_0j10
private theorem n8391_0_0j0 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t0
private theorem n8391_0_0j1 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t1
private theorem n8391_0_0j2 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t2
private theorem n8391_0_0j3 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t3
private theorem n8391_0_0j5 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t5
private theorem n8391_0_0j6 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8391_0_0v (fun _ => activeSpan133) n8391_0_0t6
private theorem n8391_0_0j7 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t7
private theorem n8391_0_0j8 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t8
private theorem n8391_0_0j9 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8391_0_0v (by simp) n8391_0_0t9
private theorem n8391_0_0j4 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8391_valid endpointValue8392_valid endpointPass8391_4
private theorem n8391_0_0j10 : SpanFeatureComponent (atomOwner ⟨8391,by decide⟩) 133 (⟨473373829,707788800,by decide,by decide⟩ : ℚ) (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8391_valid endpointValue8392_valid endpointPass8391_10
theorem atomReplay8391 : Numerics.SpanFeatureBounds (atomOwner ⟨8391,by decide⟩) (atomSpan ⟨8391,by decide⟩) (atomLeft ⟨8391,by decide⟩) (atomRight ⟨8391,by decide⟩) := by
  have hs : atomSpan ⟨8391,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8391,by decide⟩ = (⟨473373829,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8391,by decide⟩ = (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8391_0_0j0
  · exact n8391_0_0j1
  · exact n8391_0_0j2
  · exact n8391_0_0j3
  · exact n8391_0_0j4
  · exact n8391_0_0j5
  · exact n8391_0_0j6
  · exact n8391_0_0j7
  · exact n8391_0_0j8
  · exact n8391_0_0j9
  · exact n8391_0_0j10
private theorem n8392_0_0j0 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t0
private theorem n8392_0_0j1 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t1
private theorem n8392_0_0j2 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t2
private theorem n8392_0_0j3 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t3
private theorem n8392_0_0j5 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t5
private theorem n8392_0_0j6 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8392_0_0v (fun _ => activeSpan133) n8392_0_0t6
private theorem n8392_0_0j7 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t7
private theorem n8392_0_0j8 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t8
private theorem n8392_0_0j9 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8392_0_0v (by simp) n8392_0_0t9
private theorem n8392_0_0j4 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8392_valid endpointValue8393_valid endpointPass8392_4
private theorem n8392_0_0j10 : SpanFeatureComponent (atomOwner ⟨8392,by decide⟩) 133 (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8392_valid endpointValue8393_valid endpointPass8392_10
theorem atomReplay8392 : Numerics.SpanFeatureBounds (atomOwner ⟨8392,by decide⟩) (atomSpan ⟨8392,by decide⟩) (atomLeft ⟨8392,by decide⟩) (atomRight ⟨8392,by decide⟩) := by
  have hs : atomSpan ⟨8392,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8392,by decide⟩ = (⟨1122085489,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8392,by decide⟩ = (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8392_0_0j0
  · exact n8392_0_0j1
  · exact n8392_0_0j2
  · exact n8392_0_0j3
  · exact n8392_0_0j4
  · exact n8392_0_0j5
  · exact n8392_0_0j6
  · exact n8392_0_0j7
  · exact n8392_0_0j8
  · exact n8392_0_0j9
  · exact n8392_0_0j10
private theorem n8393_0_0j0 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t0
private theorem n8393_0_0j1 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t1
private theorem n8393_0_0j2 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t2
private theorem n8393_0_0j3 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t3
private theorem n8393_0_0j5 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t5
private theorem n8393_0_0j6 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8393_0_0v (fun _ => activeSpan133) n8393_0_0t6
private theorem n8393_0_0j7 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t7
private theorem n8393_0_0j8 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t8
private theorem n8393_0_0j9 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8393_0_0v (by simp) n8393_0_0t9
private theorem n8393_0_0j4 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8393_valid endpointValue8394_valid endpointPass8393_4
private theorem n8393_0_0j10 : SpanFeatureComponent (atomOwner ⟨8393,by decide⟩) 133 (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8393_valid endpointValue8394_valid endpointPass8393_10
theorem atomReplay8393 : Numerics.SpanFeatureBounds (atomOwner ⟨8393,by decide⟩) (atomSpan ⟨8393,by decide⟩) (atomLeft ⟨8393,by decide⟩) (atomRight ⟨8393,by decide⟩) := by
  have hs : atomSpan ⟨8393,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8393,by decide⟩ = (⟨3787086313,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8393,by decide⟩ = (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8393_0_0j0
  · exact n8393_0_0j1
  · exact n8393_0_0j2
  · exact n8393_0_0j3
  · exact n8393_0_0j4
  · exact n8393_0_0j5
  · exact n8393_0_0j6
  · exact n8393_0_0j7
  · exact n8393_0_0j8
  · exact n8393_0_0j9
  · exact n8393_0_0j10
private theorem n8394_0_0j0 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t0
private theorem n8394_0_0j1 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t1
private theorem n8394_0_0j2 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t2
private theorem n8394_0_0j3 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t3
private theorem n8394_0_0j5 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t5
private theorem n8394_0_0j6 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8394_0_0v (fun _ => activeSpan133) n8394_0_0t6
private theorem n8394_0_0j7 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t7
private theorem n8394_0_0j8 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t8
private theorem n8394_0_0j9 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8394_0_0v (by simp) n8394_0_0t9
private theorem n8394_0_0j4 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8394_valid endpointValue8395_valid endpointPass8394_4
private theorem n8394_0_0j10 : SpanFeatureComponent (atomOwner ⟨8394,by decide⟩) 133 (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) (⟨273957,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8394_valid endpointValue8395_valid endpointPass8394_10
theorem atomReplay8394 : Numerics.SpanFeatureBounds (atomOwner ⟨8394,by decide⟩) (atomSpan ⟨8394,by decide⟩) (atomLeft ⟨8394,by decide⟩) (atomRight ⟨8394,by decide⟩) := by
  have hs : atomSpan ⟨8394,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8394,by decide⟩ = (⟨30297071953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8394,by decide⟩ = (⟨273957,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8394_0_0j0
  · exact n8394_0_0j1
  · exact n8394_0_0j2
  · exact n8394_0_0j3
  · exact n8394_0_0j4
  · exact n8394_0_0j5
  · exact n8394_0_0j6
  · exact n8394_0_0j7
  · exact n8394_0_0j8
  · exact n8394_0_0j9
  · exact n8394_0_0j10
private theorem n8395_0_0j0 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t0
private theorem n8395_0_0j1 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t1
private theorem n8395_0_0j2 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t2
private theorem n8395_0_0j3 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t3
private theorem n8395_0_0j5 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t5
private theorem n8395_0_0j6 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8395_0_0v (fun _ => activeSpan133) n8395_0_0t6
private theorem n8395_0_0j7 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t7
private theorem n8395_0_0j8 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t8
private theorem n8395_0_0j9 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8395_0_0v (by simp) n8395_0_0t9
private theorem n8395_0_0j4 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8395_valid endpointValue8396_valid endpointPass8395_4
private theorem n8395_0_0j10 : SpanFeatureComponent (atomOwner ⟨8395,by decide⟩) 133 (⟨273957,409600,by decide,by decide⟩ : ℚ) (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8395_valid endpointValue8396_valid endpointPass8395_10
theorem atomReplay8395 : Numerics.SpanFeatureBounds (atomOwner ⟨8395,by decide⟩) (atomSpan ⟨8395,by decide⟩) (atomLeft ⟨8395,by decide⟩) (atomRight ⟨8395,by decide⟩) := by
  have hs : atomSpan ⟨8395,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8395,by decide⟩ = (⟨273957,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8395,by decide⟩ = (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8395_0_0j0
  · exact n8395_0_0j1
  · exact n8395_0_0j2
  · exact n8395_0_0j3
  · exact n8395_0_0j4
  · exact n8395_0_0j5
  · exact n8395_0_0j6
  · exact n8395_0_0j7
  · exact n8395_0_0j8
  · exact n8395_0_0j9
  · exact n8395_0_0j10
private theorem n8396_0_0j0 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t0
private theorem n8396_0_0j1 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t1
private theorem n8396_0_0j2 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t2
private theorem n8396_0_0j3 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t3
private theorem n8396_0_0j5 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t5
private theorem n8396_0_0j6 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8396_0_0v (fun _ => activeSpan133) n8396_0_0t6
private theorem n8396_0_0j7 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t7
private theorem n8396_0_0j8 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t8
private theorem n8396_0_0j9 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8396_0_0v (by simp) n8396_0_0t9
private theorem n8396_0_0j4 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8396_valid endpointValue8397_valid endpointPass8396_4
private theorem n8396_0_0j10 : SpanFeatureComponent (atomOwner ⟨8396,by decide⟩) 133 (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8396_valid endpointValue8397_valid endpointPass8396_10
theorem atomReplay8396 : Numerics.SpanFeatureBounds (atomOwner ⟨8396,by decide⟩) (atomSpan ⟨8396,by decide⟩) (atomLeft ⟨8396,by decide⟩) (atomRight ⟨8396,by decide⟩) := by
  have hs : atomSpan ⟨8396,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8396,by decide⟩ = (⟨30297832271,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8396,by decide⟩ = (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8396_0_0j0
  · exact n8396_0_0j1
  · exact n8396_0_0j2
  · exact n8396_0_0j3
  · exact n8396_0_0j4
  · exact n8396_0_0j5
  · exact n8396_0_0j6
  · exact n8396_0_0j7
  · exact n8396_0_0j8
  · exact n8396_0_0j9
  · exact n8396_0_0j10
private theorem n8397_0_0j0 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t0
private theorem n8397_0_0j1 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t1
private theorem n8397_0_0j2 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t2
private theorem n8397_0_0j3 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t3
private theorem n8397_0_0j5 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t5
private theorem n8397_0_0j6 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8397_0_0v (fun _ => activeSpan133) n8397_0_0t6
private theorem n8397_0_0j7 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t7
private theorem n8397_0_0j8 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t8
private theorem n8397_0_0j9 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8397_0_0v (by simp) n8397_0_0t9
private theorem n8397_0_0j4 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8397_valid endpointValue8398_valid endpointPass8397_4
private theorem n8397_0_0j10 : SpanFeatureComponent (atomOwner ⟨8397,by decide⟩) 133 (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8397_valid endpointValue8398_valid endpointPass8397_10
theorem atomReplay8397 : Numerics.SpanFeatureBounds (atomOwner ⟨8397,by decide⟩) (atomSpan ⟨8397,by decide⟩) (atomLeft ⟨8397,by decide⟩) (atomRight ⟨8397,by decide⟩) := by
  have hs : atomSpan ⟨8397,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8397,by decide⟩ = (⟨3787276391,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8397,by decide⟩ = (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8397_0_0j0
  · exact n8397_0_0j1
  · exact n8397_0_0j2
  · exact n8397_0_0j3
  · exact n8397_0_0j4
  · exact n8397_0_0j5
  · exact n8397_0_0j6
  · exact n8397_0_0j7
  · exact n8397_0_0j8
  · exact n8397_0_0j9
  · exact n8397_0_0j10
private theorem n8398_0_0j0 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t0
private theorem n8398_0_0j1 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t1
private theorem n8398_0_0j2 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t2
private theorem n8398_0_0j3 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t3
private theorem n8398_0_0j5 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t5
private theorem n8398_0_0j6 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8398_0_0v (fun _ => activeSpan133) n8398_0_0t6
private theorem n8398_0_0j7 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t7
private theorem n8398_0_0j8 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t8
private theorem n8398_0_0j9 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8398_0_0v (by simp) n8398_0_0t9
private theorem n8398_0_0j4 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8398_valid endpointValue8399_valid endpointPass8398_4
private theorem n8398_0_0j10 : SpanFeatureComponent (atomOwner ⟨8398,by decide⟩) 133 (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) (⟨473421347,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8398_valid endpointValue8399_valid endpointPass8398_10
theorem atomReplay8398 : Numerics.SpanFeatureBounds (atomOwner ⟨8398,by decide⟩) (atomSpan ⟨8398,by decide⟩) (atomLeft ⟨8398,by decide⟩) (atomRight ⟨8398,by decide⟩) := by
  have hs : atomSpan ⟨8398,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8398,by decide⟩ = (⟨1122169967,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8398,by decide⟩ = (⟨473421347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8398_0_0j0
  · exact n8398_0_0j1
  · exact n8398_0_0j2
  · exact n8398_0_0j3
  · exact n8398_0_0j4
  · exact n8398_0_0j5
  · exact n8398_0_0j6
  · exact n8398_0_0j7
  · exact n8398_0_0j8
  · exact n8398_0_0j9
  · exact n8398_0_0j10
private theorem n8399_0_0j0 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t0
private theorem n8399_0_0j1 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t1
private theorem n8399_0_0j2 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t2
private theorem n8399_0_0j3 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t3
private theorem n8399_0_0j5 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t5
private theorem n8399_0_0j6 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8399_0_0v (fun _ => activeSpan133) n8399_0_0t6
private theorem n8399_0_0j7 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t7
private theorem n8399_0_0j8 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t8
private theorem n8399_0_0j9 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8399_0_0v (by simp) n8399_0_0t9
private theorem n8399_0_0j4 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8399_valid endpointValue8400_valid endpointPass8399_4
private theorem n8399_0_0j10 : SpanFeatureComponent (atomOwner ⟨8399,by decide⟩) 133 (⟨473421347,707788800,by decide,by decide⟩ : ℚ) (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8399_valid endpointValue8400_valid endpointPass8399_10
theorem atomReplay8399 : Numerics.SpanFeatureBounds (atomOwner ⟨8399,by decide⟩) (atomSpan ⟨8399,by decide⟩) (atomLeft ⟨8399,by decide⟩) (atomRight ⟨8399,by decide⟩) := by
  have hs : atomSpan ⟨8399,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8399,by decide⟩ = (⟨473421347,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8399,by decide⟩ = (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8399_0_0j0
  · exact n8399_0_0j1
  · exact n8399_0_0j2
  · exact n8399_0_0j3
  · exact n8399_0_0j4
  · exact n8399_0_0j5
  · exact n8399_0_0j6
  · exact n8399_0_0j7
  · exact n8399_0_0j8
  · exact n8399_0_0j9
  · exact n8399_0_0j10
private theorem n8400_0_0j0 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t0
private theorem n8400_0_0j1 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t1
private theorem n8400_0_0j2 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t2
private theorem n8400_0_0j3 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t3
private theorem n8400_0_0j5 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t5
private theorem n8400_0_0j6 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8400_0_0v (fun _ => activeSpan133) n8400_0_0t6
private theorem n8400_0_0j7 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t7
private theorem n8400_0_0j8 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t8
private theorem n8400_0_0j9 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8400_0_0v (by simp) n8400_0_0t9
private theorem n8400_0_0j4 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8400_valid endpointValue8401_valid endpointPass8400_4
private theorem n8400_0_0j10 : SpanFeatureComponent (atomOwner ⟨8400,by decide⟩) 133 (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) (⟨140276471,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8400_valid endpointValue8401_valid endpointPass8400_10
theorem atomReplay8400 : Numerics.SpanFeatureBounds (atomOwner ⟨8400,by decide⟩) (atomSpan ⟨8400,by decide⟩) (atomLeft ⟨8400,by decide⟩) (atomRight ⟨8400,by decide⟩) := by
  have hs : atomSpan ⟨8400,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8400,by decide⟩ = (⟨30299342419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8400,by decide⟩ = (⟨140276471,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8400_0_0j0
  · exact n8400_0_0j1
  · exact n8400_0_0j2
  · exact n8400_0_0j3
  · exact n8400_0_0j4
  · exact n8400_0_0j5
  · exact n8400_0_0j6
  · exact n8400_0_0j7
  · exact n8400_0_0j8
  · exact n8400_0_0j9
  · exact n8400_0_0j10
private theorem n8401_0_0j0 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t0
private theorem n8401_0_0j1 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t1
private theorem n8401_0_0j2 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t2
private theorem n8401_0_0j3 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t3
private theorem n8401_0_0j5 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t5
private theorem n8401_0_0j6 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8401_0_0v (fun _ => activeSpan133) n8401_0_0t6
private theorem n8401_0_0j7 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t7
private theorem n8401_0_0j8 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t8
private theorem n8401_0_0j9 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8401_0_0v (by simp) n8401_0_0t9
private theorem n8401_0_0j4 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8401_valid endpointValue8402_valid endpointPass8401_4
private theorem n8401_0_0j10 : SpanFeatureComponent (atomOwner ⟨8401,by decide⟩) 133 (⟨140276471,209715200,by decide,by decide⟩ : ℚ) (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8401_valid endpointValue8402_valid endpointPass8401_10
theorem atomReplay8401 : Numerics.SpanFeatureBounds (atomOwner ⟨8401,by decide⟩) (atomSpan ⟨8401,by decide⟩) (atomLeft ⟨8401,by decide⟩) (atomRight ⟨8401,by decide⟩) := by
  have hs : atomSpan ⟨8401,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8401,by decide⟩ = (⟨140276471,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8401,by decide⟩ = (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8401_0_0j0
  · exact n8401_0_0j1
  · exact n8401_0_0j2
  · exact n8401_0_0j3
  · exact n8401_0_0j4
  · exact n8401_0_0j5
  · exact n8401_0_0j6
  · exact n8401_0_0j7
  · exact n8401_0_0j8
  · exact n8401_0_0j9
  · exact n8401_0_0j10
private theorem n8402_0_0j0 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t0
private theorem n8402_0_0j1 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t1
private theorem n8402_0_0j2 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t2
private theorem n8402_0_0j3 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t3
private theorem n8402_0_0j5 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t5
private theorem n8402_0_0j6 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8402_0_0v (fun _ => activeSpan133) n8402_0_0t6
private theorem n8402_0_0j7 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t7
private theorem n8402_0_0j8 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t8
private theorem n8402_0_0j9 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8402_0_0v (by simp) n8402_0_0t9
private theorem n8402_0_0j4 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8402_valid endpointValue8403_valid endpointPass8402_4
private theorem n8402_0_0j10 : SpanFeatureComponent (atomOwner ⟨8402,by decide⟩) 133 (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) (⟨59180597,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8402_valid endpointValue8403_valid endpointPass8402_10
theorem atomReplay8402 : Numerics.SpanFeatureBounds (atomOwner ⟨8402,by decide⟩) (atomSpan ⟨8402,by decide⟩) (atomLeft ⟨8402,by decide⟩) (atomRight ⟨8402,by decide⟩) := by
  have hs : atomSpan ⟨8402,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8402,by decide⟩ = (⟨30300092153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8402,by decide⟩ = (⟨59180597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8402_0_0j0
  · exact n8402_0_0j1
  · exact n8402_0_0j2
  · exact n8402_0_0j3
  · exact n8402_0_0j4
  · exact n8402_0_0j5
  · exact n8402_0_0j6
  · exact n8402_0_0j7
  · exact n8402_0_0j8
  · exact n8402_0_0j9
  · exact n8402_0_0j10
private theorem n8403_0_0j0 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t0
private theorem n8403_0_0j1 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t1
private theorem n8403_0_0j2 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t2
private theorem n8403_0_0j3 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t3
private theorem n8403_0_0j5 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t5
private theorem n8403_0_0j6 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8403_0_0v (fun _ => activeSpan133) n8403_0_0t6
private theorem n8403_0_0j7 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t7
private theorem n8403_0_0j8 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t8
private theorem n8403_0_0j9 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8403_0_0v (by simp) n8403_0_0t9
private theorem n8403_0_0j4 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8403_valid endpointValue8404_valid endpointPass8403_4
private theorem n8403_0_0j10 : SpanFeatureComponent (atomOwner ⟨8403,by decide⟩) 133 (⟨59180597,88473600,by decide,by decide⟩ : ℚ) (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8403_valid endpointValue8404_valid endpointPass8403_10
theorem atomReplay8403 : Numerics.SpanFeatureBounds (atomOwner ⟨8403,by decide⟩) (atomSpan ⟨8403,by decide⟩) (atomLeft ⟨8403,by decide⟩) (atomRight ⟨8403,by decide⟩) := by
  have hs : atomSpan ⟨8403,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8403,by decide⟩ = (⟨59180597,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8403,by decide⟩ = (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8403_0_0j0
  · exact n8403_0_0j1
  · exact n8403_0_0j2
  · exact n8403_0_0j3
  · exact n8403_0_0j4
  · exact n8403_0_0j5
  · exact n8403_0_0j6
  · exact n8403_0_0j7
  · exact n8403_0_0j8
  · exact n8403_0_0j9
  · exact n8403_0_0j10
private theorem n8404_0_0j0 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t0
private theorem n8404_0_0j1 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t1
private theorem n8404_0_0j2 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t2
private theorem n8404_0_0j3 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t3
private theorem n8404_0_0j5 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t5
private theorem n8404_0_0j6 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8404_0_0v (fun _ => activeSpan133) n8404_0_0t6
private theorem n8404_0_0j7 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t7
private theorem n8404_0_0j8 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t8
private theorem n8404_0_0j9 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8404_0_0v (by simp) n8404_0_0t9
private theorem n8404_0_0j4 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8404_valid endpointValue8405_valid endpointPass8404_4
private theorem n8404_0_0j10 : SpanFeatureComponent (atomOwner ⟨8404,by decide⟩) 133 (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8404_valid endpointValue8405_valid endpointPass8404_10
theorem atomReplay8404 : Numerics.SpanFeatureBounds (atomOwner ⟨8404,by decide⟩) (atomSpan ⟨8404,by decide⟩) (atomLeft ⟨8404,by decide⟩) (atomRight ⟨8404,by decide⟩) := by
  have hs : atomSpan ⟨8404,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8404,by decide⟩ = (⟨1122253269,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8404,by decide⟩ = (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8404_0_0j0
  · exact n8404_0_0j1
  · exact n8404_0_0j2
  · exact n8404_0_0j3
  · exact n8404_0_0j4
  · exact n8404_0_0j5
  · exact n8404_0_0j6
  · exact n8404_0_0j7
  · exact n8404_0_0j8
  · exact n8404_0_0j9
  · exact n8404_0_0j10
private theorem n8405_0_0j0 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t0
private theorem n8405_0_0j1 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t1
private theorem n8405_0_0j2 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t2
private theorem n8405_0_0j3 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t3
private theorem n8405_0_0j5 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t5
private theorem n8405_0_0j6 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8405_0_0v (fun _ => activeSpan133) n8405_0_0t6
private theorem n8405_0_0j7 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t7
private theorem n8405_0_0j8 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t8
private theorem n8405_0_0j9 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8405_0_0v (by simp) n8405_0_0t9
private theorem n8405_0_0j4 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8405_valid endpointValue8406_valid endpointPass8405_4
private theorem n8405_0_0j10 : SpanFeatureComponent (atomOwner ⟨8405,by decide⟩) 133 (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8405_valid endpointValue8406_valid endpointPass8405_10
theorem atomReplay8405 : Numerics.SpanFeatureBounds (atomOwner ⟨8405,by decide⟩) (atomSpan ⟨8405,by decide⟩) (atomLeft ⟨8405,by decide⟩) (atomRight ⟨8405,by decide⟩) := by
  have hs : atomSpan ⟨8405,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8405,by decide⟩ = (⟨3787651243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8405,by decide⟩ = (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8405_0_0j0
  · exact n8405_0_0j1
  · exact n8405_0_0j2
  · exact n8405_0_0j3
  · exact n8405_0_0j4
  · exact n8405_0_0j5
  · exact n8405_0_0j6
  · exact n8405_0_0j7
  · exact n8405_0_0j8
  · exact n8405_0_0j9
  · exact n8405_0_0j10
private theorem n8406_0_0j0 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t0
private theorem n8406_0_0j1 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t1
private theorem n8406_0_0j2 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t2
private theorem n8406_0_0j3 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t3
private theorem n8406_0_0j5 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t5
private theorem n8406_0_0j6 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8406_0_0v (fun _ => activeSpan133) n8406_0_0t6
private theorem n8406_0_0j7 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t7
private theorem n8406_0_0j8 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t8
private theorem n8406_0_0j9 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8406_0_0v (by simp) n8406_0_0t9
private theorem n8406_0_0j4 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8406_valid endpointValue8407_valid endpointPass8406_4
private theorem n8406_0_0j10 : SpanFeatureComponent (atomOwner ⟨8406,by decide⟩) 133 (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) (⟨17535851,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8406_valid endpointValue8407_valid endpointPass8406_10
theorem atomReplay8406 : Numerics.SpanFeatureBounds (atomOwner ⟨8406,by decide⟩) (atomSpan ⟨8406,by decide⟩) (atomLeft ⟨8406,by decide⟩) (atomRight ⟨8406,by decide⟩) := by
  have hs : atomSpan ⟨8406,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8406,by decide⟩ = (⟨30301580701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8406,by decide⟩ = (⟨17535851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8406_0_0j0
  · exact n8406_0_0j1
  · exact n8406_0_0j2
  · exact n8406_0_0j3
  · exact n8406_0_0j4
  · exact n8406_0_0j5
  · exact n8406_0_0j6
  · exact n8406_0_0j7
  · exact n8406_0_0j8
  · exact n8406_0_0j9
  · exact n8406_0_0j10
private theorem n8407_0_0j0 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t0
private theorem n8407_0_0j1 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t1
private theorem n8407_0_0j2 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t2
private theorem n8407_0_0j3 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t3
private theorem n8407_0_0j5 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t5
private theorem n8407_0_0j6 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8407_0_0v (fun _ => activeSpan133) n8407_0_0t6
private theorem n8407_0_0j7 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t7
private theorem n8407_0_0j8 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t8
private theorem n8407_0_0j9 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8407_0_0v (by simp) n8407_0_0t9
private theorem n8407_0_0j4 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8407_valid endpointValue8408_valid endpointPass8407_4
private theorem n8407_0_0j10 : SpanFeatureComponent (atomOwner ⟨8407,by decide⟩) 133 (⟨17535851,26214400,by decide,by decide⟩ : ℚ) (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8407_valid endpointValue8408_valid endpointPass8407_10
theorem atomReplay8407 : Numerics.SpanFeatureBounds (atomOwner ⟨8407,by decide⟩) (atomSpan ⟨8407,by decide⟩) (atomLeft ⟨8407,by decide⟩) (atomRight ⟨8407,by decide⟩) := by
  have hs : atomSpan ⟨8407,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8407,by decide⟩ = (⟨17535851,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8407,by decide⟩ = (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8407_0_0j0
  · exact n8407_0_0j1
  · exact n8407_0_0j2
  · exact n8407_0_0j3
  · exact n8407_0_0j4
  · exact n8407_0_0j5
  · exact n8407_0_0j6
  · exact n8407_0_0j7
  · exact n8407_0_0j8
  · exact n8407_0_0j9
  · exact n8407_0_0j10
private theorem n8408_0_0j0 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t0
private theorem n8408_0_0j1 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t1
private theorem n8408_0_0j2 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t2
private theorem n8408_0_0j3 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t3
private theorem n8408_0_0j5 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t5
private theorem n8408_0_0j6 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8408_0_0v (fun _ => activeSpan133) n8408_0_0t6
private theorem n8408_0_0j7 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t7
private theorem n8408_0_0j8 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t8
private theorem n8408_0_0j9 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8408_0_0v (by simp) n8408_0_0t9
private theorem n8408_0_0j4 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8408_valid endpointValue8409_valid endpointPass8408_4
private theorem n8408_0_0j10 : SpanFeatureComponent (atomOwner ⟨8408,by decide⟩) 133 (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8408_valid endpointValue8409_valid endpointPass8408_10
theorem atomReplay8408 : Numerics.SpanFeatureBounds (atomOwner ⟨8408,by decide⟩) (atomSpan ⟨8408,by decide⟩) (atomLeft ⟨8408,by decide⟩) (atomRight ⟨8408,by decide⟩) := by
  have hs : atomSpan ⟨8408,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8408,by decide⟩ = (⟨30302319419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8408,by decide⟩ = (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8408_0_0j0
  · exact n8408_0_0j1
  · exact n8408_0_0j2
  · exact n8408_0_0j3
  · exact n8408_0_0j4
  · exact n8408_0_0j5
  · exact n8408_0_0j6
  · exact n8408_0_0j7
  · exact n8408_0_0j8
  · exact n8408_0_0j9
  · exact n8408_0_0j10
private theorem n8409_0_0j0 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t0
private theorem n8409_0_0j1 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t1
private theorem n8409_0_0j2 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t2
private theorem n8409_0_0j3 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t3
private theorem n8409_0_0j5 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t5
private theorem n8409_0_0j6 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8409_0_0v (fun _ => activeSpan133) n8409_0_0t6
private theorem n8409_0_0j7 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t7
private theorem n8409_0_0j8 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t8
private theorem n8409_0_0j9 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8409_0_0v (by simp) n8409_0_0t9
private theorem n8409_0_0j4 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8409_valid endpointValue8410_valid endpointPass8409_4
private theorem n8409_0_0j10 : SpanFeatureComponent (atomOwner ⟨8409,by decide⟩) 133 (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8409_valid endpointValue8410_valid endpointPass8409_10
theorem atomReplay8409 : Numerics.SpanFeatureBounds (atomOwner ⟨8409,by decide⟩) (atomSpan ⟨8409,by decide⟩) (atomLeft ⟨8409,by decide⟩) (atomRight ⟨8409,by decide⟩) := by
  have hs : atomSpan ⟨8409,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8409,by decide⟩ = (⟨3787835921,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8409,by decide⟩ = (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8409_0_0j0
  · exact n8409_0_0j1
  · exact n8409_0_0j2
  · exact n8409_0_0j3
  · exact n8409_0_0j4
  · exact n8409_0_0j5
  · exact n8409_0_0j6
  · exact n8409_0_0j7
  · exact n8409_0_0j8
  · exact n8409_0_0j9
  · exact n8409_0_0j10
private theorem n8410_0_0j0 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t0
private theorem n8410_0_0j1 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t1
private theorem n8410_0_0j2 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t2
private theorem n8410_0_0j3 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t3
private theorem n8410_0_0j5 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t5
private theorem n8410_0_0j6 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8410_0_0v (fun _ => activeSpan133) n8410_0_0t6
private theorem n8410_0_0j7 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t7
private theorem n8410_0_0j8 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t8
private theorem n8410_0_0j9 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8410_0_0v (by simp) n8410_0_0t9
private theorem n8410_0_0j4 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8410_valid endpointValue8411_valid endpointPass8410_4
private theorem n8410_0_0j10 : SpanFeatureComponent (atomOwner ⟨8410,by decide⟩) 133 (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) (⟨924787,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8410_valid endpointValue8411_valid endpointPass8410_10
theorem atomReplay8410 : Numerics.SpanFeatureBounds (atomOwner ⟨8410,by decide⟩) (atomSpan ⟨8410,by decide⟩) (atomLeft ⟨8410,by decide⟩) (atomRight ⟨8410,by decide⟩) := by
  have hs : atomSpan ⟨8410,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8410,by decide⟩ = (⟨1122335347,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8410,by decide⟩ = (⟨924787,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8410_0_0j0
  · exact n8410_0_0j1
  · exact n8410_0_0j2
  · exact n8410_0_0j3
  · exact n8410_0_0j4
  · exact n8410_0_0j5
  · exact n8410_0_0j6
  · exact n8410_0_0j7
  · exact n8410_0_0j8
  · exact n8410_0_0j9
  · exact n8410_0_0j10
private theorem n8411_0_0j0 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t0
private theorem n8411_0_0j1 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t1
private theorem n8411_0_0j2 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t2
private theorem n8411_0_0j3 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t3
private theorem n8411_0_0j5 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t5
private theorem n8411_0_0j6 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8411_0_0v (fun _ => activeSpan133) n8411_0_0t6
private theorem n8411_0_0j7 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t7
private theorem n8411_0_0j8 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t8
private theorem n8411_0_0j9 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8411_0_0v (by simp) n8411_0_0t9
private theorem n8411_0_0j4 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8411_valid endpointValue8412_valid endpointPass8411_4
private theorem n8411_0_0j10 : SpanFeatureComponent (atomOwner ⟨8411,by decide⟩) 133 (⟨924787,1382400,by decide,by decide⟩ : ℚ) (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8411_valid endpointValue8412_valid endpointPass8411_10
theorem atomReplay8411 : Numerics.SpanFeatureBounds (atomOwner ⟨8411,by decide⟩) (atomSpan ⟨8411,by decide⟩) (atomLeft ⟨8411,by decide⟩) (atomRight ⟨8411,by decide⟩) := by
  have hs : atomSpan ⟨8411,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8411,by decide⟩ = (⟨924787,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8411,by decide⟩ = (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8411_0_0j0
  · exact n8411_0_0j1
  · exact n8411_0_0j2
  · exact n8411_0_0j3
  · exact n8411_0_0j4
  · exact n8411_0_0j5
  · exact n8411_0_0j6
  · exact n8411_0_0j7
  · exact n8411_0_0j8
  · exact n8411_0_0j9
  · exact n8411_0_0j10
private theorem n8412_0_0j0 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t0
private theorem n8412_0_0j1 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t1
private theorem n8412_0_0j2 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t2
private theorem n8412_0_0j3 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t3
private theorem n8412_0_0j5 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t5
private theorem n8412_0_0j6 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8412_0_0v (fun _ => activeSpan133) n8412_0_0t6
private theorem n8412_0_0j7 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t7
private theorem n8412_0_0j8 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t8
private theorem n8412_0_0j9 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8412_0_0v (by simp) n8412_0_0t9
private theorem n8412_0_0j4 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8412_valid endpointValue8413_valid endpointPass8412_4
private theorem n8412_0_0j10 : SpanFeatureComponent (atomOwner ⟨8412,by decide⟩) 133 (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) (⟨140296989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8412_valid endpointValue8413_valid endpointPass8412_10
theorem atomReplay8412 : Numerics.SpanFeatureBounds (atomOwner ⟨8412,by decide⟩) (atomSpan ⟨8412,by decide⟩) (atomLeft ⟨8412,by decide⟩) (atomRight ⟨8412,by decide⟩) := by
  have hs : atomSpan ⟨8412,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8412,by decide⟩ = (⟨30303785503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8412,by decide⟩ = (⟨140296989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8412_0_0j0
  · exact n8412_0_0j1
  · exact n8412_0_0j2
  · exact n8412_0_0j3
  · exact n8412_0_0j4
  · exact n8412_0_0j5
  · exact n8412_0_0j6
  · exact n8412_0_0j7
  · exact n8412_0_0j8
  · exact n8412_0_0j9
  · exact n8412_0_0j10
private theorem n8413_0_0j0 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t0
private theorem n8413_0_0j1 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t1
private theorem n8413_0_0j2 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t2
private theorem n8413_0_0j3 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t3
private theorem n8413_0_0j5 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t5
private theorem n8413_0_0j6 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8413_0_0v (fun _ => activeSpan133) n8413_0_0t6
private theorem n8413_0_0j7 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t7
private theorem n8413_0_0j8 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t8
private theorem n8413_0_0j9 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8413_0_0v (by simp) n8413_0_0t9
private theorem n8413_0_0j4 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8413_valid endpointValue8414_valid endpointPass8413_4
private theorem n8413_0_0j10 : SpanFeatureComponent (atomOwner ⟨8413,by decide⟩) 133 (⟨140296989,209715200,by decide,by decide⟩ : ℚ) (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8413_valid endpointValue8414_valid endpointPass8413_10
theorem atomReplay8413 : Numerics.SpanFeatureBounds (atomOwner ⟨8413,by decide⟩) (atomSpan ⟨8413,by decide⟩) (atomLeft ⟨8413,by decide⟩) (atomRight ⟨8413,by decide⟩) := by
  have hs : atomSpan ⟨8413,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8413,by decide⟩ = (⟨140296989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8413,by decide⟩ = (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8413_0_0j0
  · exact n8413_0_0j1
  · exact n8413_0_0j2
  · exact n8413_0_0j3
  · exact n8413_0_0j4
  · exact n8413_0_0j5
  · exact n8413_0_0j6
  · exact n8413_0_0j7
  · exact n8413_0_0j8
  · exact n8413_0_0j9
  · exact n8413_0_0j10
private theorem n8414_0_0j0 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t0
private theorem n8414_0_0j1 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t1
private theorem n8414_0_0j2 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t2
private theorem n8414_0_0j3 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t3
private theorem n8414_0_0j5 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t5
private theorem n8414_0_0j6 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8414_0_0v (fun _ => activeSpan133) n8414_0_0t6
private theorem n8414_0_0j7 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t7
private theorem n8414_0_0j8 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t8
private theorem n8414_0_0j9 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8414_0_0v (by simp) n8414_0_0t9
private theorem n8414_0_0j4 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8414_valid endpointValue8415_valid endpointPass8414_4
private theorem n8414_0_0j10 : SpanFeatureComponent (atomOwner ⟨8414,by decide⟩) 133 (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) (⟨473513671,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8414_valid endpointValue8415_valid endpointPass8414_10
theorem atomReplay8414 : Numerics.SpanFeatureBounds (atomOwner ⟨8414,by decide⟩) (atomSpan ⟨8414,by decide⟩) (atomLeft ⟨8414,by decide⟩) (atomRight ⟨8414,by decide⟩) := by
  have hs : atomSpan ⟨8414,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8414,by decide⟩ = (⟨30304512773,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8414,by decide⟩ = (⟨473513671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8414_0_0j0
  · exact n8414_0_0j1
  · exact n8414_0_0j2
  · exact n8414_0_0j3
  · exact n8414_0_0j4
  · exact n8414_0_0j5
  · exact n8414_0_0j6
  · exact n8414_0_0j7
  · exact n8414_0_0j8
  · exact n8414_0_0j9
  · exact n8414_0_0j10
private theorem n8415_0_0j0 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t0
private theorem n8415_0_0j1 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t1
private theorem n8415_0_0j2 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t2
private theorem n8415_0_0j3 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t3
private theorem n8415_0_0j5 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t5
private theorem n8415_0_0j6 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes133) n8415_0_0v (fun _ => activeSpan133) n8415_0_0t6
private theorem n8415_0_0j7 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t7
private theorem n8415_0_0j8 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t8
private theorem n8415_0_0j9 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8415_0_0v (by simp) n8415_0_0t9
private theorem n8415_0_0j4 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion140.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8415_valid endpointValue8416_valid endpointPass8415_4
private theorem n8415_0_0j10 : SpanFeatureComponent (atomOwner ⟨8415,by decide⟩) 133 (⟨473513671,707788800,by decide,by decide⟩ : ℚ) (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion388.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8415_valid endpointValue8416_valid endpointPass8415_10
theorem atomReplay8415 : Numerics.SpanFeatureBounds (atomOwner ⟨8415,by decide⟩) (atomSpan ⟨8415,by decide⟩) (atomLeft ⟨8415,by decide⟩) (atomRight ⟨8415,by decide⟩) := by
  have hs : atomSpan ⟨8415,by decide⟩ = 133 := by decide +kernel
  have hl : atomLeft ⟨8415,by decide⟩ = (⟨473513671,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8415,by decide⟩ = (⟨1122416153,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8415_0_0j0
  · exact n8415_0_0j1
  · exact n8415_0_0j2
  · exact n8415_0_0j3
  · exact n8415_0_0j4
  · exact n8415_0_0j5
  · exact n8415_0_0j6
  · exact n8415_0_0j7
  · exact n8415_0_0j8
  · exact n8415_0_0j9
  · exact n8415_0_0j10

theorem replayPart262 : CoversIndices AtomReplayed 8384 8416 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8384 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8384
  · intro h
    exact atomReplay8385
  · intro h
    exact atomReplay8386
  · intro h
    exact atomReplay8387
  · intro h
    exact atomReplay8388
  · intro h
    exact atomReplay8389
  · intro h
    exact atomReplay8390
  · intro h
    exact atomReplay8391
  · intro h
    exact atomReplay8392
  · intro h
    exact atomReplay8393
  · intro h
    exact atomReplay8394
  · intro h
    exact atomReplay8395
  · intro h
    exact atomReplay8396
  · intro h
    exact atomReplay8397
  · intro h
    exact atomReplay8398
  · intro h
    exact atomReplay8399
  · intro h
    exact atomReplay8400
  · intro h
    exact atomReplay8401
  · intro h
    exact atomReplay8402
  · intro h
    exact atomReplay8403
  · intro h
    exact atomReplay8404
  · intro h
    exact atomReplay8405
  · intro h
    exact atomReplay8406
  · intro h
    exact atomReplay8407
  · intro h
    exact atomReplay8408
  · intro h
    exact atomReplay8409
  · intro h
    exact atomReplay8410
  · intro h
    exact atomReplay8411
  · intro h
    exact atomReplay8412
  · intro h
    exact atomReplay8413
  · intro h
    exact atomReplay8414
  · intro h
    exact atomReplay8415
end Frankl.CertificateFeature
