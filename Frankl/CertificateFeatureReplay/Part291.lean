import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part291
import Frankl.CertificateFeatureReplay.Part289
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9312_0_0j0 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t0
private theorem n9312_0_0j1 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t1
private theorem n9312_0_0j2 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t2
private theorem n9312_0_0j3 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t3
private theorem n9312_0_0j5 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t5
private theorem n9312_0_0j6 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9312_0_0v (fun _ => activeSpan135) n9312_0_0t6
private theorem n9312_0_0j7 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t7
private theorem n9312_0_0j8 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t8
private theorem n9312_0_0j9 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9312_0_0v (by simp) n9312_0_0t9
private theorem n9312_0_0j4 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9312_valid endpointValue9313_valid endpointPass9312_4
private theorem n9312_0_0j10 : SpanFeatureComponent (atomOwner ⟨9312,by decide⟩) 135 (⟨443551,655360,by decide,by decide⟩ : ℚ) (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9312_valid endpointValue9313_valid endpointPass9312_10
theorem atomReplay9312 : Numerics.SpanFeatureBounds (atomOwner ⟨9312,by decide⟩) (atomSpan ⟨9312,by decide⟩) (atomLeft ⟨9312,by decide⟩) (atomRight ⟨9312,by decide⟩) := by
  have hs : atomSpan ⟨9312,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9312,by decide⟩ = (⟨443551,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9312,by decide⟩ = (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9312_0_0j0
  · exact n9312_0_0j1
  · exact n9312_0_0j2
  · exact n9312_0_0j3
  · exact n9312_0_0j4
  · exact n9312_0_0j5
  · exact n9312_0_0j6
  · exact n9312_0_0j7
  · exact n9312_0_0j8
  · exact n9312_0_0j9
  · exact n9312_0_0j10
private theorem n9313_0_0j0 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t0
private theorem n9313_0_0j1 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t1
private theorem n9313_0_0j2 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t2
private theorem n9313_0_0j3 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t3
private theorem n9313_0_0j5 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t5
private theorem n9313_0_0j6 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9313_0_0v (fun _ => activeSpan135) n9313_0_0t6
private theorem n9313_0_0j7 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t7
private theorem n9313_0_0j8 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t8
private theorem n9313_0_0j9 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9313_0_0v (by simp) n9313_0_0t9
private theorem n9313_0_0j4 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9313_valid endpointValue9314_valid endpointPass9313_4
private theorem n9313_0_0j10 : SpanFeatureComponent (atomOwner ⟨9313,by decide⟩) 135 (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9313_valid endpointValue9314_valid endpointPass9313_10
theorem atomReplay9313 : Numerics.SpanFeatureBounds (atomOwner ⟨9313,by decide⟩) (atomSpan ⟨9313,by decide⟩) (atomLeft ⟨9313,by decide⟩) (atomRight ⟨9313,by decide⟩) := by
  have hs : atomSpan ⟨9313,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9313,by decide⟩ = (⟨30658672151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9313,by decide⟩ = (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9313_0_0j0
  · exact n9313_0_0j1
  · exact n9313_0_0j2
  · exact n9313_0_0j3
  · exact n9313_0_0j4
  · exact n9313_0_0j5
  · exact n9313_0_0j6
  · exact n9313_0_0j7
  · exact n9313_0_0j8
  · exact n9313_0_0j9
  · exact n9313_0_0j10
private theorem n9314_0_0j0 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t0
private theorem n9314_0_0j1 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t1
private theorem n9314_0_0j2 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t2
private theorem n9314_0_0j3 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t3
private theorem n9314_0_0j5 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t5
private theorem n9314_0_0j6 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9314_0_0v (fun _ => activeSpan135) n9314_0_0t6
private theorem n9314_0_0j7 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t7
private theorem n9314_0_0j8 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t8
private theorem n9314_0_0j9 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9314_0_0v (by simp) n9314_0_0t9
private theorem n9314_0_0j4 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9314_valid endpointValue9315_valid endpointPass9314_4
private theorem n9314_0_0j10 : SpanFeatureComponent (atomOwner ⟨9314,by decide⟩) 135 (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) (⟨227107611,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9314_valid endpointValue9315_valid endpointPass9314_10
theorem atomReplay9314 : Numerics.SpanFeatureBounds (atomOwner ⟨9314,by decide⟩) (atomSpan ⟨9314,by decide⟩) (atomLeft ⟨9314,by decide⟩) (atomRight ⟨9314,by decide⟩) := by
  have hs : atomSpan ⟨9314,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9314,by decide⟩ = (⟨3832387451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9314,by decide⟩ = (⟨227107611,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9314_0_0j0
  · exact n9314_0_0j1
  · exact n9314_0_0j2
  · exact n9314_0_0j3
  · exact n9314_0_0j4
  · exact n9314_0_0j5
  · exact n9314_0_0j6
  · exact n9314_0_0j7
  · exact n9314_0_0j8
  · exact n9314_0_0j9
  · exact n9314_0_0j10
private theorem n9315_0_0j0 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t0
private theorem n9315_0_0j1 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t1
private theorem n9315_0_0j2 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t2
private theorem n9315_0_0j3 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t3
private theorem n9315_0_0j5 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t5
private theorem n9315_0_0j6 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9315_0_0v (fun _ => activeSpan135) n9315_0_0t6
private theorem n9315_0_0j7 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t7
private theorem n9315_0_0j8 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t8
private theorem n9315_0_0j9 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9315_0_0v (by simp) n9315_0_0t9
private theorem n9315_0_0j4 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9315_valid endpointValue9316_valid endpointPass9315_4
private theorem n9315_0_0j10 : SpanFeatureComponent (atomOwner ⟨9315,by decide⟩) 135 (⟨227107611,335544320,by decide,by decide⟩ : ℚ) (⟨479061809,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9315_valid endpointValue9316_valid endpointPass9315_10
theorem atomReplay9315 : Numerics.SpanFeatureBounds (atomOwner ⟨9315,by decide⟩) (atomSpan ⟨9315,by decide⟩) (atomLeft ⟨9315,by decide⟩) (atomRight ⟨9315,by decide⟩) := by
  have hs : atomSpan ⟨9315,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9315,by decide⟩ = (⟨227107611,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9315,by decide⟩ = (⟨479061809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9315_0_0j0
  · exact n9315_0_0j1
  · exact n9315_0_0j2
  · exact n9315_0_0j3
  · exact n9315_0_0j4
  · exact n9315_0_0j5
  · exact n9315_0_0j6
  · exact n9315_0_0j7
  · exact n9315_0_0j8
  · exact n9315_0_0j9
  · exact n9315_0_0j10
private theorem n9316_0_0j0 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t0
private theorem n9316_0_0j1 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t1
private theorem n9316_0_0j2 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t2
private theorem n9316_0_0j3 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t3
private theorem n9316_0_0j5 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t5
private theorem n9316_0_0j6 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9316_0_0v (fun _ => activeSpan135) n9316_0_0t6
private theorem n9316_0_0j7 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t7
private theorem n9316_0_0j8 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t8
private theorem n9316_0_0j9 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9316_0_0v (by simp) n9316_0_0t9
private theorem n9316_0_0j4 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9316_valid endpointValue9317_valid endpointPass9316_4
private theorem n9316_0_0j10 : SpanFeatureComponent (atomOwner ⟨9316,by decide⟩) 135 (⟨479061809,707788800,by decide,by decide⟩ : ℚ) (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9316_valid endpointValue9317_valid endpointPass9316_10
theorem atomReplay9316 : Numerics.SpanFeatureBounds (atomOwner ⟨9316,by decide⟩) (atomSpan ⟨9316,by decide⟩) (atomLeft ⟨9316,by decide⟩) (atomRight ⟨9316,by decide⟩) := by
  have hs : atomSpan ⟨9316,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9316,by decide⟩ = (⟨479061809,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9316,by decide⟩ = (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9316_0_0j0
  · exact n9316_0_0j1
  · exact n9316_0_0j2
  · exact n9316_0_0j3
  · exact n9316_0_0j4
  · exact n9316_0_0j5
  · exact n9316_0_0j6
  · exact n9316_0_0j7
  · exact n9316_0_0j8
  · exact n9316_0_0j9
  · exact n9316_0_0j10
private theorem n9317_0_0j0 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t0
private theorem n9317_0_0j1 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t1
private theorem n9317_0_0j2 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t2
private theorem n9317_0_0j3 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t3
private theorem n9317_0_0j5 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t5
private theorem n9317_0_0j6 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9317_0_0v (fun _ => activeSpan135) n9317_0_0t6
private theorem n9317_0_0j7 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t7
private theorem n9317_0_0j8 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t8
private theorem n9317_0_0j9 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9317_0_0v (by simp) n9317_0_0t9
private theorem n9317_0_0j4 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9317_valid endpointValue9318_valid endpointPass9317_4
private theorem n9317_0_0j10 : SpanFeatureComponent (atomOwner ⟨9317,by decide⟩) 135 (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) (⟨141948211,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9317_valid endpointValue9318_valid endpointPass9317_10
theorem atomReplay9317 : Numerics.SpanFeatureBounds (atomOwner ⟨9317,by decide⟩) (atomSpan ⟨9317,by decide⟩) (atomLeft ⟨9317,by decide⟩) (atomRight ⟨9317,by decide⟩) := by
  have hs : atomSpan ⟨9317,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9317,by decide⟩ = (⟨1226415379,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9317,by decide⟩ = (⟨141948211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9317_0_0j0
  · exact n9317_0_0j1
  · exact n9317_0_0j2
  · exact n9317_0_0j3
  · exact n9317_0_0j4
  · exact n9317_0_0j5
  · exact n9317_0_0j6
  · exact n9317_0_0j7
  · exact n9317_0_0j8
  · exact n9317_0_0j9
  · exact n9317_0_0j10
private theorem n9318_0_0j0 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t0
private theorem n9318_0_0j1 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t1
private theorem n9318_0_0j2 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t2
private theorem n9318_0_0j3 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t3
private theorem n9318_0_0j5 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t5
private theorem n9318_0_0j6 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9318_0_0v (fun _ => activeSpan135) n9318_0_0t6
private theorem n9318_0_0j7 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t7
private theorem n9318_0_0j8 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t8
private theorem n9318_0_0j9 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9318_0_0v (by simp) n9318_0_0t9
private theorem n9318_0_0j4 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9318_valid endpointValue9319_valid endpointPass9318_4
private theorem n9318_0_0j10 : SpanFeatureComponent (atomOwner ⟨9318,by decide⟩) 135 (⟨141948211,209715200,by decide,by decide⟩ : ℚ) (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9318_valid endpointValue9319_valid endpointPass9318_10
theorem atomReplay9318 : Numerics.SpanFeatureBounds (atomOwner ⟨9318,by decide⟩) (atomSpan ⟨9318,by decide⟩) (atomLeft ⟨9318,by decide⟩) (atomRight ⟨9318,by decide⟩) := by
  have hs : atomSpan ⟨9318,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9318,by decide⟩ = (⟨141948211,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9318,by decide⟩ = (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9318_0_0j0
  · exact n9318_0_0j1
  · exact n9318_0_0j2
  · exact n9318_0_0j3
  · exact n9318_0_0j4
  · exact n9318_0_0j5
  · exact n9318_0_0j6
  · exact n9318_0_0j7
  · exact n9318_0_0j8
  · exact n9318_0_0j9
  · exact n9318_0_0j10
private theorem n9319_0_0j0 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t0
private theorem n9319_0_0j1 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t1
private theorem n9319_0_0j2 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t2
private theorem n9319_0_0j3 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t3
private theorem n9319_0_0j5 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t5
private theorem n9319_0_0j6 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9319_0_0v (fun _ => activeSpan135) n9319_0_0t6
private theorem n9319_0_0j7 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t7
private theorem n9319_0_0j8 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t8
private theorem n9319_0_0j9 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9319_0_0v (by simp) n9319_0_0t9
private theorem n9319_0_0j4 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9319_valid endpointValue9320_valid endpointPass9319_4
private theorem n9319_0_0j10 : SpanFeatureComponent (atomOwner ⟨9319,by decide⟩) 135 (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) (⟨23393,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9319_valid endpointValue9320_valid endpointPass9319_10
theorem atomReplay9319 : Numerics.SpanFeatureBounds (atomOwner ⟨9319,by decide⟩) (atomSpan ⟨9319,by decide⟩) (atomLeft ⟨9319,by decide⟩) (atomRight ⟨9319,by decide⟩) := by
  have hs : atomSpan ⟨9319,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9319,by decide⟩ = (⟨30661243073,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9319,by decide⟩ = (⟨23393,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9319_0_0j0
  · exact n9319_0_0j1
  · exact n9319_0_0j2
  · exact n9319_0_0j3
  · exact n9319_0_0j4
  · exact n9319_0_0j5
  · exact n9319_0_0j6
  · exact n9319_0_0j7
  · exact n9319_0_0j8
  · exact n9319_0_0j9
  · exact n9319_0_0j10
private theorem n9320_0_0j0 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t0
private theorem n9320_0_0j1 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t1
private theorem n9320_0_0j2 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t2
private theorem n9320_0_0j3 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t3
private theorem n9320_0_0j5 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t5
private theorem n9320_0_0j6 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9320_0_0v (fun _ => activeSpan135) n9320_0_0t6
private theorem n9320_0_0j7 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t7
private theorem n9320_0_0j8 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t8
private theorem n9320_0_0j9 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9320_0_0v (by simp) n9320_0_0t9
private theorem n9320_0_0j4 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9320_valid endpointValue9321_valid endpointPass9320_4
private theorem n9320_0_0j10 : SpanFeatureComponent (atomOwner ⟨9320,by decide⟩) 135 (⟨23393,34560,by decide,by decide⟩ : ℚ) (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9320_valid endpointValue9321_valid endpointPass9320_10
theorem atomReplay9320 : Numerics.SpanFeatureBounds (atomOwner ⟨9320,by decide⟩) (atomSpan ⟨9320,by decide⟩) (atomLeft ⟨9320,by decide⟩) (atomRight ⟨9320,by decide⟩) := by
  have hs : atomSpan ⟨9320,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9320,by decide⟩ = (⟨23393,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9320,by decide⟩ = (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9320_0_0j0
  · exact n9320_0_0j1
  · exact n9320_0_0j2
  · exact n9320_0_0j3
  · exact n9320_0_0j4
  · exact n9320_0_0j5
  · exact n9320_0_0j6
  · exact n9320_0_0j7
  · exact n9320_0_0j8
  · exact n9320_0_0j9
  · exact n9320_0_0j10
private theorem n9321_0_0j0 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t0
private theorem n9321_0_0j1 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t1
private theorem n9321_0_0j2 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t2
private theorem n9321_0_0j3 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t3
private theorem n9321_0_0j5 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t5
private theorem n9321_0_0j6 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9321_0_0v (fun _ => activeSpan135) n9321_0_0t6
private theorem n9321_0_0j7 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t7
private theorem n9321_0_0j8 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t8
private theorem n9321_0_0j9 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9321_0_0v (by simp) n9321_0_0t9
private theorem n9321_0_0j4 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9321_valid endpointValue9322_valid endpointPass9321_4
private theorem n9321_0_0j10 : SpanFeatureComponent (atomOwner ⟨9321,by decide⟩) 135 (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9321_valid endpointValue9322_valid endpointPass9321_10
theorem atomReplay9321 : Numerics.SpanFeatureBounds (atomOwner ⟨9321,by decide⟩) (atomSpan ⟨9321,by decide⟩) (atomLeft ⟨9321,by decide⟩) (atomRight ⟨9321,by decide⟩) := by
  have hs : atomSpan ⟨9321,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9321,by decide⟩ = (⟨1135633453,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9321,by decide⟩ = (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9321_0_0j0
  · exact n9321_0_0j1
  · exact n9321_0_0j2
  · exact n9321_0_0j3
  · exact n9321_0_0j4
  · exact n9321_0_0j5
  · exact n9321_0_0j6
  · exact n9321_0_0j7
  · exact n9321_0_0j8
  · exact n9321_0_0j9
  · exact n9321_0_0j10
private theorem n9322_0_0j0 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t0
private theorem n9322_0_0j1 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t1
private theorem n9322_0_0j2 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t2
private theorem n9322_0_0j3 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t3
private theorem n9322_0_0j5 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t5
private theorem n9322_0_0j6 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9322_0_0v (fun _ => activeSpan135) n9322_0_0t6
private theorem n9322_0_0j7 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t7
private theorem n9322_0_0j8 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t8
private theorem n9322_0_0j9 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9322_0_0v (by simp) n9322_0_0t9
private theorem n9322_0_0j4 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9322_valid endpointValue9323_valid endpointPass9322_4
private theorem n9322_0_0j10 : SpanFeatureComponent (atomOwner ⟨9322,by decide⟩) 135 (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9322_valid endpointValue9323_valid endpointPass9322_10
theorem atomReplay9322 : Numerics.SpanFeatureBounds (atomOwner ⟨9322,by decide⟩) (atomSpan ⟨9322,by decide⟩) (atomLeft ⟨9322,by decide⟩) (atomRight ⟨9322,by decide⟩) := by
  have hs : atomSpan ⟨9322,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9322,by decide⟩ = (⟨766563347,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9322,by decide⟩ = (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9322_0_0j0
  · exact n9322_0_0j1
  · exact n9322_0_0j2
  · exact n9322_0_0j3
  · exact n9322_0_0j4
  · exact n9322_0_0j5
  · exact n9322_0_0j6
  · exact n9322_0_0j7
  · exact n9322_0_0j8
  · exact n9322_0_0j9
  · exact n9322_0_0j10
private theorem n9323_0_0j0 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t0
private theorem n9323_0_0j1 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t1
private theorem n9323_0_0j2 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t2
private theorem n9323_0_0j3 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t3
private theorem n9323_0_0j5 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t5
private theorem n9323_0_0j6 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9323_0_0v (fun _ => activeSpan135) n9323_0_0t6
private theorem n9323_0_0j7 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t7
private theorem n9323_0_0j8 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t8
private theorem n9323_0_0j9 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9323_0_0v (by simp) n9323_0_0t9
private theorem n9323_0_0j4 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9323_valid endpointValue9324_valid endpointPass9323_4
private theorem n9323_0_0j10 : SpanFeatureComponent (atomOwner ⟨9323,by decide⟩) 135 (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) (⟨17745021,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9323_valid endpointValue9324_valid endpointPass9323_10
theorem atomReplay9323 : Numerics.SpanFeatureBounds (atomOwner ⟨9323,by decide⟩) (atomSpan ⟨9323,by decide⟩) (atomLeft ⟨9323,by decide⟩) (atomRight ⟨9323,by decide⟩) := by
  have hs : atomSpan ⟨9323,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9323,by decide⟩ = (⟨30662964901,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9323,by decide⟩ = (⟨17745021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9323_0_0j0
  · exact n9323_0_0j1
  · exact n9323_0_0j2
  · exact n9323_0_0j3
  · exact n9323_0_0j4
  · exact n9323_0_0j5
  · exact n9323_0_0j6
  · exact n9323_0_0j7
  · exact n9323_0_0j8
  · exact n9323_0_0j9
  · exact n9323_0_0j10
private theorem n9324_0_0j0 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t0
private theorem n9324_0_0j1 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t1
private theorem n9324_0_0j2 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t2
private theorem n9324_0_0j3 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t3
private theorem n9324_0_0j5 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t5
private theorem n9324_0_0j6 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9324_0_0v (fun _ => activeSpan135) n9324_0_0t6
private theorem n9324_0_0j7 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t7
private theorem n9324_0_0j8 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t8
private theorem n9324_0_0j9 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9324_0_0v (by simp) n9324_0_0t9
private theorem n9324_0_0j4 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9324_valid endpointValue9325_valid endpointPass9324_4
private theorem n9324_0_0j10 : SpanFeatureComponent (atomOwner ⟨9324,by decide⟩) 135 (⟨17745021,26214400,by decide,by decide⟩ : ℚ) (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9324_valid endpointValue9325_valid endpointPass9324_10
theorem atomReplay9324 : Numerics.SpanFeatureBounds (atomOwner ⟨9324,by decide⟩) (atomSpan ⟨9324,by decide⟩) (atomLeft ⟨9324,by decide⟩) (atomRight ⟨9324,by decide⟩) := by
  have hs : atomSpan ⟨9324,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9324,by decide⟩ = (⟨17745021,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9324,by decide⟩ = (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9324_0_0j0
  · exact n9324_0_0j1
  · exact n9324_0_0j2
  · exact n9324_0_0j3
  · exact n9324_0_0j4
  · exact n9324_0_0j5
  · exact n9324_0_0j6
  · exact n9324_0_0j7
  · exact n9324_0_0j8
  · exact n9324_0_0j9
  · exact n9324_0_0j10
private theorem n9325_0_0j0 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t0
private theorem n9325_0_0j1 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t1
private theorem n9325_0_0j2 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t2
private theorem n9325_0_0j3 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t3
private theorem n9325_0_0j5 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t5
private theorem n9325_0_0j6 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9325_0_0v (fun _ => activeSpan135) n9325_0_0t6
private theorem n9325_0_0j7 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t7
private theorem n9325_0_0j8 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t8
private theorem n9325_0_0j9 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9325_0_0v (by simp) n9325_0_0t9
private theorem n9325_0_0j4 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9325_valid endpointValue9326_valid endpointPass9325_4
private theorem n9325_0_0j10 : SpanFeatureComponent (atomOwner ⟨9325,by decide⟩) 135 (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9325_valid endpointValue9326_valid endpointPass9325_10
theorem atomReplay9325 : Numerics.SpanFeatureBounds (atomOwner ⟨9325,by decide⟩) (atomSpan ⟨9325,by decide⟩) (atomLeft ⟨9325,by decide⟩) (atomRight ⟨9325,by decide⟩) := by
  have hs : atomSpan ⟨9325,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9325,by decide⟩ = (⟨6132765607,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9325,by decide⟩ = (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9325_0_0j0
  · exact n9325_0_0j1
  · exact n9325_0_0j2
  · exact n9325_0_0j3
  · exact n9325_0_0j4
  · exact n9325_0_0j5
  · exact n9325_0_0j6
  · exact n9325_0_0j7
  · exact n9325_0_0j8
  · exact n9325_0_0j9
  · exact n9325_0_0j10
private theorem n9326_0_0j0 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t0
private theorem n9326_0_0j1 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t1
private theorem n9326_0_0j2 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t2
private theorem n9326_0_0j3 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t3
private theorem n9326_0_0j5 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t5
private theorem n9326_0_0j6 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9326_0_0v (fun _ => activeSpan135) n9326_0_0t6
private theorem n9326_0_0j7 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t7
private theorem n9326_0_0j8 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t8
private theorem n9326_0_0j9 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9326_0_0v (by simp) n9326_0_0t9
private theorem n9326_0_0j4 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9326_valid endpointValue9327_valid endpointPass9326_4
private theorem n9326_0_0j10 : SpanFeatureComponent (atomOwner ⟨9326,by decide⟩) 135 (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) (⟨227145871,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9326_valid endpointValue9327_valid endpointPass9326_10
theorem atomReplay9326 : Numerics.SpanFeatureBounds (atomOwner ⟨9326,by decide⟩) (atomSpan ⟨9326,by decide⟩) (atomLeft ⟨9326,by decide⟩) (atomRight ⟨9326,by decide⟩) := by
  have hs : atomSpan ⟨9326,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9326,by decide⟩ = (⟨3833032517,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9326,by decide⟩ = (⟨227145871,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9326_0_0j0
  · exact n9326_0_0j1
  · exact n9326_0_0j2
  · exact n9326_0_0j3
  · exact n9326_0_0j4
  · exact n9326_0_0j5
  · exact n9326_0_0j6
  · exact n9326_0_0j7
  · exact n9326_0_0j8
  · exact n9326_0_0j9
  · exact n9326_0_0j10
private theorem n9327_0_0j0 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t0
private theorem n9327_0_0j1 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t1
private theorem n9327_0_0j2 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t2
private theorem n9327_0_0j3 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t3
private theorem n9327_0_0j5 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t5
private theorem n9327_0_0j6 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9327_0_0v (fun _ => activeSpan135) n9327_0_0t6
private theorem n9327_0_0j7 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t7
private theorem n9327_0_0j8 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t8
private theorem n9327_0_0j9 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9327_0_0v (by simp) n9327_0_0t9
private theorem n9327_0_0j4 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9327_valid endpointValue9328_valid endpointPass9327_4
private theorem n9327_0_0j10 : SpanFeatureComponent (atomOwner ⟨9327,by decide⟩) 135 (⟨227145871,335544320,by decide,by decide⟩ : ℚ) (⟨59892823,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9327_valid endpointValue9328_valid endpointPass9327_10
theorem atomReplay9327 : Numerics.SpanFeatureBounds (atomOwner ⟨9327,by decide⟩) (atomSpan ⟨9327,by decide⟩) (atomLeft ⟨9327,by decide⟩) (atomRight ⟨9327,by decide⟩) := by
  have hs : atomSpan ⟨9327,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9327,by decide⟩ = (⟨227145871,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9327,by decide⟩ = (⟨59892823,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9327_0_0j0
  · exact n9327_0_0j1
  · exact n9327_0_0j2
  · exact n9327_0_0j3
  · exact n9327_0_0j4
  · exact n9327_0_0j5
  · exact n9327_0_0j6
  · exact n9327_0_0j7
  · exact n9327_0_0j8
  · exact n9327_0_0j9
  · exact n9327_0_0j10
private theorem n9328_0_0j0 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t0
private theorem n9328_0_0j1 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t1
private theorem n9328_0_0j2 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t2
private theorem n9328_0_0j3 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t3
private theorem n9328_0_0j5 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t5
private theorem n9328_0_0j6 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9328_0_0v (fun _ => activeSpan135) n9328_0_0t6
private theorem n9328_0_0j7 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t7
private theorem n9328_0_0j8 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t8
private theorem n9328_0_0j9 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9328_0_0v (by simp) n9328_0_0t9
private theorem n9328_0_0j4 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9328_valid endpointValue9329_valid endpointPass9328_4
private theorem n9328_0_0j10 : SpanFeatureComponent (atomOwner ⟨9328,by decide⟩) 135 (⟨59892823,88473600,by decide,by decide⟩ : ℚ) (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9328_valid endpointValue9329_valid endpointPass9328_10
theorem atomReplay9328 : Numerics.SpanFeatureBounds (atomOwner ⟨9328,by decide⟩) (atomSpan ⟨9328,by decide⟩) (atomLeft ⟨9328,by decide⟩) (atomRight ⟨9328,by decide⟩) := by
  have hs : atomSpan ⟨9328,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9328,by decide⟩ = (⟨59892823,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9328,by decide⟩ = (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9328_0_0j0
  · exact n9328_0_0j1
  · exact n9328_0_0j2
  · exact n9328_0_0j3
  · exact n9328_0_0j4
  · exact n9328_0_0j5
  · exact n9328_0_0j6
  · exact n9328_0_0j7
  · exact n9328_0_0j8
  · exact n9328_0_0j9
  · exact n9328_0_0j10
private theorem n9329_0_0j0 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t0
private theorem n9329_0_0j1 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t1
private theorem n9329_0_0j2 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t2
private theorem n9329_0_0j3 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t3
private theorem n9329_0_0j5 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t5
private theorem n9329_0_0j6 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9329_0_0v (fun _ => activeSpan135) n9329_0_0t6
private theorem n9329_0_0j7 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t7
private theorem n9329_0_0j8 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t8
private theorem n9329_0_0j9 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9329_0_0v (by simp) n9329_0_0t9
private theorem n9329_0_0j4 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9329_valid endpointValue9330_valid endpointPass9329_4
private theorem n9329_0_0j10 : SpanFeatureComponent (atomOwner ⟨9329,by decide⟩) 135 (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) (⟨28394437,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9329_valid endpointValue9330_valid endpointPass9329_10
theorem atomReplay9329 : Numerics.SpanFeatureBounds (atomOwner ⟨9329,by decide⟩) (atomSpan ⟨9329,by decide⟩) (atomLeft ⟨9329,by decide⟩) (atomRight ⟨9329,by decide⟩) := by
  have hs : atomSpan ⟨9329,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9329,by decide⟩ = (⟨30665558503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9329,by decide⟩ = (⟨28394437,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9329_0_0j0
  · exact n9329_0_0j1
  · exact n9329_0_0j2
  · exact n9329_0_0j3
  · exact n9329_0_0j4
  · exact n9329_0_0j5
  · exact n9329_0_0j6
  · exact n9329_0_0j7
  · exact n9329_0_0j8
  · exact n9329_0_0j9
  · exact n9329_0_0j10
private theorem n9330_0_0j0 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t0
private theorem n9330_0_0j1 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t1
private theorem n9330_0_0j2 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t2
private theorem n9330_0_0j3 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t3
private theorem n9330_0_0j5 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t5
private theorem n9330_0_0j6 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9330_0_0v (fun _ => activeSpan135) n9330_0_0t6
private theorem n9330_0_0j7 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t7
private theorem n9330_0_0j8 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t8
private theorem n9330_0_0j9 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9330_0_0v (by simp) n9330_0_0t9
private theorem n9330_0_0j4 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9330_valid endpointValue9331_valid endpointPass9330_4
private theorem n9330_0_0j10 : SpanFeatureComponent (atomOwner ⟨9330,by decide⟩) 135 (⟨28394437,41943040,by decide,by decide⟩ : ℚ) (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9330_valid endpointValue9331_valid endpointPass9330_10
theorem atomReplay9330 : Numerics.SpanFeatureBounds (atomOwner ⟨9330,by decide⟩) (atomSpan ⟨9330,by decide⟩) (atomLeft ⟨9330,by decide⟩) (atomRight ⟨9330,by decide⟩) := by
  have hs : atomSpan ⟨9330,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9330,by decide⟩ = (⟨28394437,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9330,by decide⟩ = (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9330_0_0j0
  · exact n9330_0_0j1
  · exact n9330_0_0j2
  · exact n9330_0_0j3
  · exact n9330_0_0j4
  · exact n9330_0_0j5
  · exact n9330_0_0j6
  · exact n9330_0_0j7
  · exact n9330_0_0j8
  · exact n9330_0_0j9
  · exact n9330_0_0j10
private theorem n9331_0_0j0 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t0
private theorem n9331_0_0j1 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t1
private theorem n9331_0_0j2 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t2
private theorem n9331_0_0j3 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t3
private theorem n9331_0_0j5 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t5
private theorem n9331_0_0j6 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9331_0_0v (fun _ => activeSpan135) n9331_0_0t6
private theorem n9331_0_0j7 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t7
private theorem n9331_0_0j8 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t8
private theorem n9331_0_0j9 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9331_0_0v (by simp) n9331_0_0t9
private theorem n9331_0_0j4 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9331_valid endpointValue9332_valid endpointPass9331_4
private theorem n9331_0_0j10 : SpanFeatureComponent (atomOwner ⟨9331,by decide⟩) 135 (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) (⟨95833937,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9331_valid endpointValue9332_valid endpointPass9331_10
theorem atomReplay9331 : Numerics.SpanFeatureBounds (atomOwner ⟨9331,by decide⟩) (atomSpan ⟨9331,by decide⟩) (atomLeft ⟨9331,by decide⟩) (atomRight ⟨9331,by decide⟩) := by
  have hs : atomSpan ⟨9331,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9331,by decide⟩ = (⟨30666425741,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9331,by decide⟩ = (⟨95833937,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9331_0_0j0
  · exact n9331_0_0j1
  · exact n9331_0_0j2
  · exact n9331_0_0j3
  · exact n9331_0_0j4
  · exact n9331_0_0j5
  · exact n9331_0_0j6
  · exact n9331_0_0j7
  · exact n9331_0_0j8
  · exact n9331_0_0j9
  · exact n9331_0_0j10
private theorem n9332_0_0j0 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t0
private theorem n9332_0_0j1 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t1
private theorem n9332_0_0j2 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t2
private theorem n9332_0_0j3 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t3
private theorem n9332_0_0j5 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t5
private theorem n9332_0_0j6 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9332_0_0v (fun _ => activeSpan135) n9332_0_0t6
private theorem n9332_0_0j7 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t7
private theorem n9332_0_0j8 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t8
private theorem n9332_0_0j9 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9332_0_0v (by simp) n9332_0_0t9
private theorem n9332_0_0j4 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9332_valid endpointValue9333_valid endpointPass9332_4
private theorem n9332_0_0j10 : SpanFeatureComponent (atomOwner ⟨9332,by decide⟩) 135 (⟨95833937,141557760,by decide,by decide⟩ : ℚ) (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9332_valid endpointValue9333_valid endpointPass9332_10
theorem atomReplay9332 : Numerics.SpanFeatureBounds (atomOwner ⟨9332,by decide⟩) (atomSpan ⟨9332,by decide⟩) (atomLeft ⟨9332,by decide⟩) (atomRight ⟨9332,by decide⟩) := by
  have hs : atomSpan ⟨9332,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9332,by decide⟩ = (⟨95833937,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9332,by decide⟩ = (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9332_0_0j0
  · exact n9332_0_0j1
  · exact n9332_0_0j2
  · exact n9332_0_0j3
  · exact n9332_0_0j4
  · exact n9332_0_0j5
  · exact n9332_0_0j6
  · exact n9332_0_0j7
  · exact n9332_0_0j8
  · exact n9332_0_0j9
  · exact n9332_0_0j10
private theorem n9333_0_0j0 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t0
private theorem n9333_0_0j1 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t1
private theorem n9333_0_0j2 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t2
private theorem n9333_0_0j3 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t3
private theorem n9333_0_0j5 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t5
private theorem n9333_0_0j6 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9333_0_0v (fun _ => activeSpan135) n9333_0_0t6
private theorem n9333_0_0j7 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t7
private theorem n9333_0_0j8 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t8
private theorem n9333_0_0j9 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9333_0_0v (by simp) n9333_0_0t9
private theorem n9333_0_0j4 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9333_valid endpointValue9334_valid endpointPass9333_4
private theorem n9333_0_0j10 : SpanFeatureComponent (atomOwner ⟨9333,by decide⟩) 135 (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9333_valid endpointValue9334_valid endpointPass9333_10
theorem atomReplay9333 : Numerics.SpanFeatureBounds (atomOwner ⟨9333,by decide⟩) (atomSpan ⟨9333,by decide⟩) (atomLeft ⟨9333,by decide⟩) (atomRight ⟨9333,by decide⟩) := by
  have hs : atomSpan ⟨9333,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9333,by decide⟩ = (⟨1135825713,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9333,by decide⟩ = (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9333_0_0j0
  · exact n9333_0_0j1
  · exact n9333_0_0j2
  · exact n9333_0_0j3
  · exact n9333_0_0j4
  · exact n9333_0_0j5
  · exact n9333_0_0j6
  · exact n9333_0_0j7
  · exact n9333_0_0j8
  · exact n9333_0_0j9
  · exact n9333_0_0j10
private theorem n9334_0_0j0 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t0
private theorem n9334_0_0j1 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t1
private theorem n9334_0_0j2 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t2
private theorem n9334_0_0j3 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t3
private theorem n9334_0_0j5 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t5
private theorem n9334_0_0j6 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9334_0_0v (fun _ => activeSpan135) n9334_0_0t6
private theorem n9334_0_0j7 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t7
private theorem n9334_0_0j8 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t8
private theorem n9334_0_0j9 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9334_0_0v (by simp) n9334_0_0t9
private theorem n9334_0_0j4 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9334_valid endpointValue9335_valid endpointPass9334_4
private theorem n9334_0_0j10 : SpanFeatureComponent (atomOwner ⟨9334,by decide⟩) 135 (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9334_valid endpointValue9335_valid endpointPass9334_10
theorem atomReplay9334 : Numerics.SpanFeatureBounds (atomOwner ⟨9334,by decide⟩) (atomSpan ⟨9334,by decide⟩) (atomLeft ⟨9334,by decide⟩) (atomRight ⟨9334,by decide⟩) := by
  have hs : atomSpan ⟨9334,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9334,by decide⟩ = (⟨3833466121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9334,by decide⟩ = (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9334_0_0j0
  · exact n9334_0_0j1
  · exact n9334_0_0j2
  · exact n9334_0_0j3
  · exact n9334_0_0j4
  · exact n9334_0_0j5
  · exact n9334_0_0j6
  · exact n9334_0_0j7
  · exact n9334_0_0j8
  · exact n9334_0_0j9
  · exact n9334_0_0j10
private theorem n9335_0_0j0 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t0
private theorem n9335_0_0j1 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t1
private theorem n9335_0_0j2 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t2
private theorem n9335_0_0j3 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t3
private theorem n9335_0_0j5 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t5
private theorem n9335_0_0j6 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9335_0_0v (fun _ => activeSpan135) n9335_0_0t6
private theorem n9335_0_0j7 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t7
private theorem n9335_0_0j8 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t8
private theorem n9335_0_0j9 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9335_0_0v (by simp) n9335_0_0t9
private theorem n9335_0_0j4 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9335_valid endpointValue9336_valid endpointPass9335_4
private theorem n9335_0_0j10 : SpanFeatureComponent (atomOwner ⟨9335,by decide⟩) 135 (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) (⟨277313,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9335_valid endpointValue9336_valid endpointPass9335_10
theorem atomReplay9335 : Numerics.SpanFeatureBounds (atomOwner ⟨9335,by decide⟩) (atomSpan ⟨9335,by decide⟩) (atomLeft ⟨9335,by decide⟩) (atomRight ⟨9335,by decide⟩) := by
  have hs : atomSpan ⟨9335,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9335,by decide⟩ = (⟨6133632797,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9335,by decide⟩ = (⟨277313,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9335_0_0j0
  · exact n9335_0_0j1
  · exact n9335_0_0j2
  · exact n9335_0_0j3
  · exact n9335_0_0j4
  · exact n9335_0_0j5
  · exact n9335_0_0j6
  · exact n9335_0_0j7
  · exact n9335_0_0j8
  · exact n9335_0_0j9
  · exact n9335_0_0j10
private theorem n9336_0_0j0 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t0
private theorem n9336_0_0j1 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t1
private theorem n9336_0_0j2 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t2
private theorem n9336_0_0j3 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t3
private theorem n9336_0_0j5 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t5
private theorem n9336_0_0j6 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9336_0_0v (fun _ => activeSpan135) n9336_0_0t6
private theorem n9336_0_0j7 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t7
private theorem n9336_0_0j8 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t8
private theorem n9336_0_0j9 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9336_0_0v (by simp) n9336_0_0t9
private theorem n9336_0_0j4 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9336_valid endpointValue9337_valid endpointPass9336_4
private theorem n9336_0_0j10 : SpanFeatureComponent (atomOwner ⟨9336,by decide⟩) 135 (⟨277313,409600,by decide,by decide⟩ : ℚ) (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9336_valid endpointValue9337_valid endpointPass9336_10
theorem atomReplay9336 : Numerics.SpanFeatureBounds (atomOwner ⟨9336,by decide⟩) (atomSpan ⟨9336,by decide⟩) (atomLeft ⟨9336,by decide⟩) (atomRight ⟨9336,by decide⟩) := by
  have hs : atomSpan ⟨9336,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9336,by decide⟩ = (⟨277313,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9336,by decide⟩ = (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9336_0_0j0
  · exact n9336_0_0j1
  · exact n9336_0_0j2
  · exact n9336_0_0j3
  · exact n9336_0_0j4
  · exact n9336_0_0j5
  · exact n9336_0_0j6
  · exact n9336_0_0j7
  · exact n9336_0_0j8
  · exact n9336_0_0j9
  · exact n9336_0_0j10
private theorem n9337_0_0j0 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t0
private theorem n9337_0_0j1 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t1
private theorem n9337_0_0j2 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t2
private theorem n9337_0_0j3 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t3
private theorem n9337_0_0j5 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t5
private theorem n9337_0_0j6 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9337_0_0v (fun _ => activeSpan135) n9337_0_0t6
private theorem n9337_0_0j7 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t7
private theorem n9337_0_0j8 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t8
private theorem n9337_0_0j9 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9337_0_0v (by simp) n9337_0_0t9
private theorem n9337_0_0j4 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9337_valid endpointValue9338_valid endpointPass9337_4
private theorem n9337_0_0j10 : SpanFeatureComponent (atomOwner ⟨9337,by decide⟩) 135 (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9337_valid endpointValue9338_valid endpointPass9337_10
theorem atomReplay9337 : Numerics.SpanFeatureBounds (atomOwner ⟨9337,by decide⟩) (atomSpan ⟨9337,by decide⟩) (atomLeft ⟨9337,by decide⟩) (atomRight ⟨9337,by decide⟩) := by
  have hs : atomSpan ⟨9337,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9337,by decide⟩ = (⟨6133806979,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9337,by decide⟩ = (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9337_0_0j0
  · exact n9337_0_0j1
  · exact n9337_0_0j2
  · exact n9337_0_0j3
  · exact n9337_0_0j4
  · exact n9337_0_0j5
  · exact n9337_0_0j6
  · exact n9337_0_0j7
  · exact n9337_0_0j8
  · exact n9337_0_0j9
  · exact n9337_0_0j10
private theorem n9338_0_0j0 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t0
private theorem n9338_0_0j1 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t1
private theorem n9338_0_0j2 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t2
private theorem n9338_0_0j3 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t3
private theorem n9338_0_0j5 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t5
private theorem n9338_0_0j6 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9338_0_0v (fun _ => activeSpan135) n9338_0_0t6
private theorem n9338_0_0j7 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t7
private theorem n9338_0_0j8 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t8
private theorem n9338_0_0j9 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9338_0_0v (by simp) n9338_0_0t9
private theorem n9338_0_0j4 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9338_valid endpointValue9339_valid endpointPass9338_4
private theorem n9338_0_0j10 : SpanFeatureComponent (atomOwner ⟨9338,by decide⟩) 135 (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9338_valid endpointValue9339_valid endpointPass9338_10
theorem atomReplay9338 : Numerics.SpanFeatureBounds (atomOwner ⟨9338,by decide⟩) (atomSpan ⟨9338,by decide⟩) (atomLeft ⟨9338,by decide⟩) (atomRight ⟨9338,by decide⟩) := by
  have hs : atomSpan ⟨9338,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9338,by decide⟩ = (⟨3833683847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9338,by decide⟩ = (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9338_0_0j0
  · exact n9338_0_0j1
  · exact n9338_0_0j2
  · exact n9338_0_0j3
  · exact n9338_0_0j4
  · exact n9338_0_0j5
  · exact n9338_0_0j6
  · exact n9338_0_0j7
  · exact n9338_0_0j8
  · exact n9338_0_0j9
  · exact n9338_0_0j10
private theorem n9339_0_0j0 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t0
private theorem n9339_0_0j1 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t1
private theorem n9339_0_0j2 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t2
private theorem n9339_0_0j3 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t3
private theorem n9339_0_0j5 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t5
private theorem n9339_0_0j6 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9339_0_0v (fun _ => activeSpan135) n9339_0_0t6
private theorem n9339_0_0j7 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t7
private theorem n9339_0_0j8 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t8
private theorem n9339_0_0j9 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9339_0_0v (by simp) n9339_0_0t9
private theorem n9339_0_0j4 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9339_valid endpointValue9340_valid endpointPass9339_4
private theorem n9339_0_0j10 : SpanFeatureComponent (atomOwner ⟨9339,by decide⟩) 135 (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) (⟨95844823,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9339_valid endpointValue9340_valid endpointPass9339_10
theorem atomReplay9339 : Numerics.SpanFeatureBounds (atomOwner ⟨9339,by decide⟩) (atomSpan ⟨9339,by decide⟩) (atomLeft ⟨9339,by decide⟩) (atomRight ⟨9339,by decide⟩) := by
  have hs : atomSpan ⟨9339,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9339,by decide⟩ = (⟨1135922479,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9339,by decide⟩ = (⟨95844823,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9339_0_0j0
  · exact n9339_0_0j1
  · exact n9339_0_0j2
  · exact n9339_0_0j3
  · exact n9339_0_0j4
  · exact n9339_0_0j5
  · exact n9339_0_0j6
  · exact n9339_0_0j7
  · exact n9339_0_0j8
  · exact n9339_0_0j9
  · exact n9339_0_0j10
private theorem n9340_0_0j0 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t0
private theorem n9340_0_0j1 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t1
private theorem n9340_0_0j2 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t2
private theorem n9340_0_0j3 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t3
private theorem n9340_0_0j5 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t5
private theorem n9340_0_0j6 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9340_0_0v (fun _ => activeSpan135) n9340_0_0t6
private theorem n9340_0_0j7 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t7
private theorem n9340_0_0j8 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t8
private theorem n9340_0_0j9 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9340_0_0v (by simp) n9340_0_0t9
private theorem n9340_0_0j4 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9340_valid endpointValue9341_valid endpointPass9340_4
private theorem n9340_0_0j10 : SpanFeatureComponent (atomOwner ⟨9340,by decide⟩) 135 (⟨95844823,141557760,by decide,by decide⟩ : ℚ) (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9340_valid endpointValue9341_valid endpointPass9340_10
theorem atomReplay9340 : Numerics.SpanFeatureBounds (atomOwner ⟨9340,by decide⟩) (atomSpan ⟨9340,by decide⟩) (atomLeft ⟨9340,by decide⟩) (atomRight ⟨9340,by decide⟩) := by
  have hs : atomSpan ⟨9340,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9340,by decide⟩ = (⟨95844823,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9340,by decide⟩ = (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9340_0_0j0
  · exact n9340_0_0j1
  · exact n9340_0_0j2
  · exact n9340_0_0j3
  · exact n9340_0_0j4
  · exact n9340_0_0j5
  · exact n9340_0_0j6
  · exact n9340_0_0j7
  · exact n9340_0_0j8
  · exact n9340_0_0j9
  · exact n9340_0_0j10
private theorem n9341_0_0j0 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t0
private theorem n9341_0_0j1 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t1
private theorem n9341_0_0j2 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t2
private theorem n9341_0_0j3 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t3
private theorem n9341_0_0j5 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t5
private theorem n9341_0_0j6 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9341_0_0v (fun _ => activeSpan135) n9341_0_0t6
private theorem n9341_0_0j7 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t7
private theorem n9341_0_0j8 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t8
private theorem n9341_0_0j9 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9341_0_0v (by simp) n9341_0_0t9
private theorem n9341_0_0j4 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9341_valid endpointValue9342_valid endpointPass9341_4
private theorem n9341_0_0j10 : SpanFeatureComponent (atomOwner ⟨9341,by decide⟩) 135 (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) (⟨5679855,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9341_valid endpointValue9342_valid endpointPass9341_10
theorem atomReplay9341 : Numerics.SpanFeatureBounds (atomOwner ⟨9341,by decide⟩) (atomSpan ⟨9341,by decide⟩) (atomLeft ⟨9341,by decide⟩) (atomRight ⟨9341,by decide⟩) := by
  have hs : atomSpan ⟨9341,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9341,by decide⟩ = (⟨30670780051,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9341,by decide⟩ = (⟨5679855,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9341_0_0j0
  · exact n9341_0_0j1
  · exact n9341_0_0j2
  · exact n9341_0_0j3
  · exact n9341_0_0j4
  · exact n9341_0_0j5
  · exact n9341_0_0j6
  · exact n9341_0_0j7
  · exact n9341_0_0j8
  · exact n9341_0_0j9
  · exact n9341_0_0j10
private theorem n9342_0_0j0 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t0
private theorem n9342_0_0j1 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t1
private theorem n9342_0_0j2 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t2
private theorem n9342_0_0j3 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t3
private theorem n9342_0_0j5 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t5
private theorem n9342_0_0j6 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9342_0_0v (fun _ => activeSpan135) n9342_0_0t6
private theorem n9342_0_0j7 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t7
private theorem n9342_0_0j8 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t8
private theorem n9342_0_0j9 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9342_0_0v (by simp) n9342_0_0t9
private theorem n9342_0_0j4 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9342_valid endpointValue9343_valid endpointPass9342_4
private theorem n9342_0_0j10 : SpanFeatureComponent (atomOwner ⟨9342,by decide⟩) 135 (⟨5679855,8388608,by decide,by decide⟩ : ℚ) (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9342_valid endpointValue9343_valid endpointPass9342_10
theorem atomReplay9342 : Numerics.SpanFeatureBounds (atomOwner ⟨9342,by decide⟩) (atomSpan ⟨9342,by decide⟩) (atomLeft ⟨9342,by decide⟩) (atomRight ⟨9342,by decide⟩) := by
  have hs : atomSpan ⟨9342,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9342,by decide⟩ = (⟨5679855,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9342,by decide⟩ = (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9342_0_0j0
  · exact n9342_0_0j1
  · exact n9342_0_0j2
  · exact n9342_0_0j3
  · exact n9342_0_0j4
  · exact n9342_0_0j5
  · exact n9342_0_0j6
  · exact n9342_0_0j7
  · exact n9342_0_0j8
  · exact n9342_0_0j9
  · exact n9342_0_0j10
private theorem n9343_0_0j0 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t0
private theorem n9343_0_0j1 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t1
private theorem n9343_0_0j2 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t2
private theorem n9343_0_0j3 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t3
private theorem n9343_0_0j5 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t5
private theorem n9343_0_0j6 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9343_0_0v (fun _ => activeSpan135) n9343_0_0t6
private theorem n9343_0_0j7 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t7
private theorem n9343_0_0j8 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t8
private theorem n9343_0_0j9 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9343_0_0v (by simp) n9343_0_0t9
private theorem n9343_0_0j4 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9343_valid endpointValue9344_valid endpointPass9343_4
private theorem n9343_0_0j10 : SpanFeatureComponent (atomOwner ⟨9343,by decide⟩) 135 (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) (⟨59906429,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9343_valid endpointValue9344_valid endpointPass9343_10
theorem atomReplay9343 : Numerics.SpanFeatureBounds (atomOwner ⟨9343,by decide⟩) (atomSpan ⟨9343,by decide⟩) (atomLeft ⟨9343,by decide⟩) (atomRight ⟨9343,by decide⟩) := by
  have hs : atomSpan ⟨9343,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9343,by decide⟩ = (⟨30671654201,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9343,by decide⟩ = (⟨59906429,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9343_0_0j0
  · exact n9343_0_0j1
  · exact n9343_0_0j2
  · exact n9343_0_0j3
  · exact n9343_0_0j4
  · exact n9343_0_0j5
  · exact n9343_0_0j6
  · exact n9343_0_0j7
  · exact n9343_0_0j8
  · exact n9343_0_0j9
  · exact n9343_0_0j10

theorem replayPart291 : CoversIndices AtomReplayed 9312 9344 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9312 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9312
  · intro h
    exact atomReplay9313
  · intro h
    exact atomReplay9314
  · intro h
    exact atomReplay9315
  · intro h
    exact atomReplay9316
  · intro h
    exact atomReplay9317
  · intro h
    exact atomReplay9318
  · intro h
    exact atomReplay9319
  · intro h
    exact atomReplay9320
  · intro h
    exact atomReplay9321
  · intro h
    exact atomReplay9322
  · intro h
    exact atomReplay9323
  · intro h
    exact atomReplay9324
  · intro h
    exact atomReplay9325
  · intro h
    exact atomReplay9326
  · intro h
    exact atomReplay9327
  · intro h
    exact atomReplay9328
  · intro h
    exact atomReplay9329
  · intro h
    exact atomReplay9330
  · intro h
    exact atomReplay9331
  · intro h
    exact atomReplay9332
  · intro h
    exact atomReplay9333
  · intro h
    exact atomReplay9334
  · intro h
    exact atomReplay9335
  · intro h
    exact atomReplay9336
  · intro h
    exact atomReplay9337
  · intro h
    exact atomReplay9338
  · intro h
    exact atomReplay9339
  · intro h
    exact atomReplay9340
  · intro h
    exact atomReplay9341
  · intro h
    exact atomReplay9342
  · intro h
    exact atomReplay9343
end Frankl.CertificateFeature
