import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part148
import Frankl.CertificateFeatureReplay.Part146
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4736_0_0j0 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t0
private theorem n4736_0_0j1 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t1
private theorem n4736_0_0j2 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t2
private theorem n4736_0_0j3 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t3
private theorem n4736_0_0j5 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t5
private theorem n4736_0_0j6 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4736_0_0v (fun _ => activeSpan127) n4736_0_0t6
private theorem n4736_0_0j7 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t7
private theorem n4736_0_0j8 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t8
private theorem n4736_0_0j9 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4736_0_0v (by simp) n4736_0_0t9
private theorem n4736_0_0j4 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4736_valid endpointValue4737_valid endpointPass4736_4
private theorem n4736_0_0j10 : SpanFeatureComponent (atomOwner ⟨4736,by decide⟩) 127 (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4736_valid endpointValue4737_valid endpointPass4736_10
theorem atomReplay4736 : Numerics.SpanFeatureBounds (atomOwner ⟨4736,by decide⟩) (atomSpan ⟨4736,by decide⟩) (atomLeft ⟨4736,by decide⟩) (atomRight ⟨4736,by decide⟩) := by
  have hs : atomSpan ⟨4736,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4736,by decide⟩ = (⟨3617966609,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4736,by decide⟩ = (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4736_0_0j0
  · exact n4736_0_0j1
  · exact n4736_0_0j2
  · exact n4736_0_0j3
  · exact n4736_0_0j4
  · exact n4736_0_0j5
  · exact n4736_0_0j6
  · exact n4736_0_0j7
  · exact n4736_0_0j8
  · exact n4736_0_0j9
  · exact n4736_0_0j10
private theorem n4737_0_0j0 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t0
private theorem n4737_0_0j1 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t1
private theorem n4737_0_0j2 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t2
private theorem n4737_0_0j3 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t3
private theorem n4737_0_0j5 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t5
private theorem n4737_0_0j6 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4737_0_0v (fun _ => activeSpan127) n4737_0_0t6
private theorem n4737_0_0j7 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t7
private theorem n4737_0_0j8 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t8
private theorem n4737_0_0j9 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4737_0_0v (by simp) n4737_0_0t9
private theorem n4737_0_0j4 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4737_valid endpointValue4738_valid endpointPass4737_4
private theorem n4737_0_0j10 : SpanFeatureComponent (atomOwner ⟨4737,by decide⟩) 127 (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) (⟨176663,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4737_valid endpointValue4738_valid endpointPass4737_10
theorem atomReplay4737 : Numerics.SpanFeatureBounds (atomOwner ⟨4737,by decide⟩) (atomSpan ⟨4737,by decide⟩) (atomLeft ⟨4737,by decide⟩) (atomRight ⟨4737,by decide⟩) := by
  have hs : atomSpan ⟨4737,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4737,by decide⟩ = (⟨1072003699,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4737,by decide⟩ = (⟨176663,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4737_0_0j0
  · exact n4737_0_0j1
  · exact n4737_0_0j2
  · exact n4737_0_0j3
  · exact n4737_0_0j4
  · exact n4737_0_0j5
  · exact n4737_0_0j6
  · exact n4737_0_0j7
  · exact n4737_0_0j8
  · exact n4737_0_0j9
  · exact n4737_0_0j10
private theorem n4738_0_0j0 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t0
private theorem n4738_0_0j1 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t1
private theorem n4738_0_0j2 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t2
private theorem n4738_0_0j3 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t3
private theorem n4738_0_0j5 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t5
private theorem n4738_0_0j6 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4738_0_0v (fun _ => activeSpan127) n4738_0_0t6
private theorem n4738_0_0j7 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t7
private theorem n4738_0_0j8 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t8
private theorem n4738_0_0j9 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4738_0_0v (by simp) n4738_0_0t9
private theorem n4738_0_0j4 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4738_valid endpointValue4739_valid endpointPass4738_4
private theorem n4738_0_0j10 : SpanFeatureComponent (atomOwner ⟨4738,by decide⟩) 127 (⟨176663,276480,by decide,by decide⟩ : ℚ) (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4738_valid endpointValue4739_valid endpointPass4738_10
theorem atomReplay4738 : Numerics.SpanFeatureBounds (atomOwner ⟨4738,by decide⟩) (atomSpan ⟨4738,by decide⟩) (atomLeft ⟨4738,by decide⟩) (atomRight ⟨4738,by decide⟩) := by
  have hs : atomSpan ⟨4738,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4738,by decide⟩ = (⟨176663,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4738,by decide⟩ = (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4738_0_0j0
  · exact n4738_0_0j1
  · exact n4738_0_0j2
  · exact n4738_0_0j3
  · exact n4738_0_0j4
  · exact n4738_0_0j5
  · exact n4738_0_0j6
  · exact n4738_0_0j7
  · exact n4738_0_0j8
  · exact n4738_0_0j9
  · exact n4738_0_0j10
private theorem n4739_0_0j0 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t0
private theorem n4739_0_0j1 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t1
private theorem n4739_0_0j2 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t2
private theorem n4739_0_0j3 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t3
private theorem n4739_0_0j5 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t5
private theorem n4739_0_0j6 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4739_0_0v (fun _ => activeSpan127) n4739_0_0t6
private theorem n4739_0_0j7 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t7
private theorem n4739_0_0j8 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t8
private theorem n4739_0_0j9 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4739_0_0v (by simp) n4739_0_0t9
private theorem n4739_0_0j4 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4739_valid endpointValue4740_valid endpointPass4739_4
private theorem n4739_0_0j10 : SpanFeatureComponent (atomOwner ⟨4739,by decide⟩) 127 (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) (⟨134005533,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4739_valid endpointValue4740_valid endpointPass4739_10
theorem atomReplay4739 : Numerics.SpanFeatureBounds (atomOwner ⟨4739,by decide⟩) (atomSpan ⟨4739,by decide⟩) (atomLeft ⟨4739,by decide⟩) (atomRight ⟨4739,by decide⟩) := by
  have hs : atomSpan ⟨4739,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4739,by decide⟩ = (⟨28944831007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4739,by decide⟩ = (⟨134005533,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4739_0_0j0
  · exact n4739_0_0j1
  · exact n4739_0_0j2
  · exact n4739_0_0j3
  · exact n4739_0_0j4
  · exact n4739_0_0j5
  · exact n4739_0_0j6
  · exact n4739_0_0j7
  · exact n4739_0_0j8
  · exact n4739_0_0j9
  · exact n4739_0_0j10
private theorem n4740_0_0j0 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t0
private theorem n4740_0_0j1 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t1
private theorem n4740_0_0j2 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t2
private theorem n4740_0_0j3 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t3
private theorem n4740_0_0j5 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t5
private theorem n4740_0_0j6 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4740_0_0v (fun _ => activeSpan127) n4740_0_0t6
private theorem n4740_0_0j7 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t7
private theorem n4740_0_0j8 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t8
private theorem n4740_0_0j9 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4740_0_0v (by simp) n4740_0_0t9
private theorem n4740_0_0j4 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4740_valid endpointValue4741_valid endpointPass4740_4
private theorem n4740_0_0j10 : SpanFeatureComponent (atomOwner ⟨4740,by decide⟩) 127 (⟨134005533,209715200,by decide,by decide⟩ : ℚ) (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4740_valid endpointValue4741_valid endpointPass4740_10
theorem atomReplay4740 : Numerics.SpanFeatureBounds (atomOwner ⟨4740,by decide⟩) (atomSpan ⟨4740,by decide⟩) (atomLeft ⟨4740,by decide⟩) (atomRight ⟨4740,by decide⟩) := by
  have hs : atomSpan ⟨4740,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4740,by decide⟩ = (⟨134005533,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4740,by decide⟩ = (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4740_0_0j0
  · exact n4740_0_0j1
  · exact n4740_0_0j2
  · exact n4740_0_0j3
  · exact n4740_0_0j4
  · exact n4740_0_0j5
  · exact n4740_0_0j6
  · exact n4740_0_0j7
  · exact n4740_0_0j8
  · exact n4740_0_0j9
  · exact n4740_0_0j10
private theorem n4741_0_0j0 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t0
private theorem n4741_0_0j1 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t1
private theorem n4741_0_0j2 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t2
private theorem n4741_0_0j3 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t3
private theorem n4741_0_0j5 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t5
private theorem n4741_0_0j6 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4741_0_0v (fun _ => activeSpan127) n4741_0_0t6
private theorem n4741_0_0j7 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t7
private theorem n4741_0_0j8 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t8
private theorem n4741_0_0j9 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4741_0_0v (by simp) n4741_0_0t9
private theorem n4741_0_0j4 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4741_valid endpointValue4742_valid endpointPass4741_4
private theorem n4741_0_0j10 : SpanFeatureComponent (atomOwner ⟨4741,by decide⟩) 127 (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) (⟨452280007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4741_valid endpointValue4742_valid endpointPass4741_10
theorem atomReplay4741 : Numerics.SpanFeatureBounds (atomOwner ⟨4741,by decide⟩) (atomSpan ⟨4741,by decide⟩) (atomLeft ⟨4741,by decide⟩) (atomRight ⟨4741,by decide⟩) := by
  have hs : atomSpan ⟨4741,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4741,by decide⟩ = (⟨28945558277,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4741,by decide⟩ = (⟨452280007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4741_0_0j0
  · exact n4741_0_0j1
  · exact n4741_0_0j2
  · exact n4741_0_0j3
  · exact n4741_0_0j4
  · exact n4741_0_0j5
  · exact n4741_0_0j6
  · exact n4741_0_0j7
  · exact n4741_0_0j8
  · exact n4741_0_0j9
  · exact n4741_0_0j10
private theorem n4742_0_0j0 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t0
private theorem n4742_0_0j1 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t1
private theorem n4742_0_0j2 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t2
private theorem n4742_0_0j3 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t3
private theorem n4742_0_0j5 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t5
private theorem n4742_0_0j6 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4742_0_0v (fun _ => activeSpan127) n4742_0_0t6
private theorem n4742_0_0j7 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t7
private theorem n4742_0_0j8 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t8
private theorem n4742_0_0j9 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4742_0_0v (by simp) n4742_0_0t9
private theorem n4742_0_0j4 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4742_valid endpointValue4743_valid endpointPass4742_4
private theorem n4742_0_0j10 : SpanFeatureComponent (atomOwner ⟨4742,by decide⟩) 127 (⟨452280007,707788800,by decide,by decide⟩ : ℚ) (⟨214416901,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4742_valid endpointValue4743_valid endpointPass4742_10
theorem atomReplay4742 : Numerics.SpanFeatureBounds (atomOwner ⟨4742,by decide⟩) (atomSpan ⟨4742,by decide⟩) (atomLeft ⟨4742,by decide⟩) (atomRight ⟨4742,by decide⟩) := by
  have hs : atomSpan ⟨4742,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4742,by decide⟩ = (⟨452280007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4742,by decide⟩ = (⟨214416901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4742_0_0j0
  · exact n4742_0_0j1
  · exact n4742_0_0j2
  · exact n4742_0_0j3
  · exact n4742_0_0j4
  · exact n4742_0_0j5
  · exact n4742_0_0j6
  · exact n4742_0_0j7
  · exact n4742_0_0j8
  · exact n4742_0_0j9
  · exact n4742_0_0j10
private theorem n4743_0_0j0 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t0
private theorem n4743_0_0j1 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t1
private theorem n4743_0_0j2 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t2
private theorem n4743_0_0j3 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t3
private theorem n4743_0_0j5 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t5
private theorem n4743_0_0j6 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4743_0_0v (fun _ => activeSpan127) n4743_0_0t6
private theorem n4743_0_0j7 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t7
private theorem n4743_0_0j8 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t8
private theorem n4743_0_0j9 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4743_0_0v (by simp) n4743_0_0t9
private theorem n4743_0_0j4 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4743_valid endpointValue4744_valid endpointPass4743_4
private theorem n4743_0_0j10 : SpanFeatureComponent (atomOwner ⟨4743,by decide⟩) 127 (⟨214416901,335544320,by decide,by decide⟩ : ℚ) (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4743_valid endpointValue4744_valid endpointPass4743_10
theorem atomReplay4743 : Numerics.SpanFeatureBounds (atomOwner ⟨4743,by decide⟩) (atomSpan ⟨4743,by decide⟩) (atomLeft ⟨4743,by decide⟩) (atomRight ⟨4743,by decide⟩) := by
  have hs : atomSpan ⟨4743,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4743,by decide⟩ = (⟨214416901,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4743,by decide⟩ = (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4743_0_0j0
  · exact n4743_0_0j1
  · exact n4743_0_0j2
  · exact n4743_0_0j3
  · exact n4743_0_0j4
  · exact n4743_0_0j5
  · exact n4743_0_0j6
  · exact n4743_0_0j7
  · exact n4743_0_0j8
  · exact n4743_0_0j9
  · exact n4743_0_0j10
private theorem n4744_0_0j0 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t0
private theorem n4744_0_0j1 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t1
private theorem n4744_0_0j2 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t2
private theorem n4744_0_0j3 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t3
private theorem n4744_0_0j5 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t5
private theorem n4744_0_0j6 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4744_0_0v (fun _ => activeSpan127) n4744_0_0t6
private theorem n4744_0_0j7 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t7
private theorem n4744_0_0j8 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t8
private theorem n4744_0_0j9 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4744_0_0v (by simp) n4744_0_0t9
private theorem n4744_0_0j4 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4744_valid endpointValue4745_valid endpointPass4744_4
private theorem n4744_0_0j10 : SpanFeatureComponent (atomOwner ⟨4744,by decide⟩) 127 (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4744_valid endpointValue4745_valid endpointPass4744_10
theorem atomReplay4744 : Numerics.SpanFeatureBounds (atomOwner ⟨4744,by decide⟩) (atomSpan ⟨4744,by decide⟩) (atomLeft ⟨4744,by decide⟩) (atomRight ⟨4744,by decide⟩) := by
  have hs : atomSpan ⟨4744,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4744,by decide⟩ = (⟨3618330229,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4744,by decide⟩ = (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4744_0_0j0
  · exact n4744_0_0j1
  · exact n4744_0_0j2
  · exact n4744_0_0j3
  · exact n4744_0_0j4
  · exact n4744_0_0j5
  · exact n4744_0_0j6
  · exact n4744_0_0j7
  · exact n4744_0_0j8
  · exact n4744_0_0j9
  · exact n4744_0_0j10
private theorem n4745_0_0j0 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t0
private theorem n4745_0_0j1 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t1
private theorem n4745_0_0j2 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t2
private theorem n4745_0_0j3 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t3
private theorem n4745_0_0j5 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t5
private theorem n4745_0_0j6 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4745_0_0v (fun _ => activeSpan127) n4745_0_0t6
private theorem n4745_0_0j7 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t7
private theorem n4745_0_0j8 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t8
private theorem n4745_0_0j9 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4745_0_0v (by simp) n4745_0_0t9
private theorem n4745_0_0j4 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4745_valid endpointValue4746_valid endpointPass4745_4
private theorem n4745_0_0j10 : SpanFeatureComponent (atomOwner ⟨4745,by decide⟩) 127 (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) (⟨2093993,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4745_valid endpointValue4746_valid endpointPass4745_10
theorem atomReplay4745 : Numerics.SpanFeatureBounds (atomOwner ⟨4745,by decide⟩) (atomSpan ⟨4745,by decide⟩) (atomLeft ⟨4745,by decide⟩) (atomRight ⟨4745,by decide⟩) := by
  have hs : atomSpan ⟨4745,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4745,by decide⟩ = (⟨28947001033,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4745,by decide⟩ = (⟨2093993,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4745_0_0j0
  · exact n4745_0_0j1
  · exact n4745_0_0j2
  · exact n4745_0_0j3
  · exact n4745_0_0j4
  · exact n4745_0_0j5
  · exact n4745_0_0j6
  · exact n4745_0_0j7
  · exact n4745_0_0j8
  · exact n4745_0_0j9
  · exact n4745_0_0j10
private theorem n4746_0_0j0 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t0
private theorem n4746_0_0j1 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t1
private theorem n4746_0_0j2 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t2
private theorem n4746_0_0j3 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t3
private theorem n4746_0_0j5 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t5
private theorem n4746_0_0j6 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4746_0_0v (fun _ => activeSpan127) n4746_0_0t6
private theorem n4746_0_0j7 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t7
private theorem n4746_0_0j8 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t8
private theorem n4746_0_0j9 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4746_0_0v (by simp) n4746_0_0t9
private theorem n4746_0_0j4 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4746_valid endpointValue4747_valid endpointPass4746_4
private theorem n4746_0_0j10 : SpanFeatureComponent (atomOwner ⟨4746,by decide⟩) 127 (⟨2093993,3276800,by decide,by decide⟩ : ℚ) (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4746_valid endpointValue4747_valid endpointPass4746_10
theorem atomReplay4746 : Numerics.SpanFeatureBounds (atomOwner ⟨4746,by decide⟩) (atomSpan ⟨4746,by decide⟩) (atomLeft ⟨4746,by decide⟩) (atomRight ⟨4746,by decide⟩) := by
  have hs : atomSpan ⟨4746,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4746,by decide⟩ = (⟨2093993,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4746,by decide⟩ = (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4746_0_0j0
  · exact n4746_0_0j1
  · exact n4746_0_0j2
  · exact n4746_0_0j3
  · exact n4746_0_0j4
  · exact n4746_0_0j5
  · exact n4746_0_0j6
  · exact n4746_0_0j7
  · exact n4746_0_0j8
  · exact n4746_0_0j9
  · exact n4746_0_0j10
private theorem n4747_0_0j0 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t0
private theorem n4747_0_0j1 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t1
private theorem n4747_0_0j2 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t2
private theorem n4747_0_0j3 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t3
private theorem n4747_0_0j5 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t5
private theorem n4747_0_0j6 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4747_0_0v (fun _ => activeSpan127) n4747_0_0t6
private theorem n4747_0_0j7 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t7
private theorem n4747_0_0j8 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t8
private theorem n4747_0_0j9 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4747_0_0v (by simp) n4747_0_0t9
private theorem n4747_0_0j4 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4747_valid endpointValue4748_valid endpointPass4747_4
private theorem n4747_0_0j10 : SpanFeatureComponent (atomOwner ⟨4747,by decide⟩) 127 (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) (⟨144740363,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4747_valid endpointValue4748_valid endpointPass4747_10
theorem atomReplay4747 : Numerics.SpanFeatureBounds (atomOwner ⟨4747,by decide⟩) (atomSpan ⟨4747,by decide⟩) (atomLeft ⟨4747,by decide⟩) (atomRight ⟨4747,by decide⟩) := by
  have hs : atomSpan ⟨4747,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4747,by decide⟩ = (⟨28947716423,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4747,by decide⟩ = (⟨144740363,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4747_0_0j0
  · exact n4747_0_0j1
  · exact n4747_0_0j2
  · exact n4747_0_0j3
  · exact n4747_0_0j4
  · exact n4747_0_0j5
  · exact n4747_0_0j6
  · exact n4747_0_0j7
  · exact n4747_0_0j8
  · exact n4747_0_0j9
  · exact n4747_0_0j10
private theorem n4748_0_0j0 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t0
private theorem n4748_0_0j1 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t1
private theorem n4748_0_0j2 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t2
private theorem n4748_0_0j3 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t3
private theorem n4748_0_0j5 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t5
private theorem n4748_0_0j6 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4748_0_0v (fun _ => activeSpan127) n4748_0_0t6
private theorem n4748_0_0j7 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t7
private theorem n4748_0_0j8 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t8
private theorem n4748_0_0j9 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4748_0_0v (by simp) n4748_0_0t9
private theorem n4748_0_0j4 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4748_valid endpointValue4749_valid endpointPass4748_4
private theorem n4748_0_0j10 : SpanFeatureComponent (atomOwner ⟨4748,by decide⟩) 127 (⟨144740363,226492416,by decide,by decide⟩ : ℚ) (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4748_valid endpointValue4749_valid endpointPass4748_10
theorem atomReplay4748 : Numerics.SpanFeatureBounds (atomOwner ⟨4748,by decide⟩) (atomSpan ⟨4748,by decide⟩) (atomLeft ⟨4748,by decide⟩) (atomRight ⟨4748,by decide⟩) := by
  have hs : atomSpan ⟨4748,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4748,by decide⟩ = (⟨144740363,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4748,by decide⟩ = (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4748_0_0j0
  · exact n4748_0_0j1
  · exact n4748_0_0j2
  · exact n4748_0_0j3
  · exact n4748_0_0j4
  · exact n4748_0_0j5
  · exact n4748_0_0j6
  · exact n4748_0_0j7
  · exact n4748_0_0j8
  · exact n4748_0_0j9
  · exact n4748_0_0j10
private theorem n4749_0_0j0 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t0
private theorem n4749_0_0j1 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t1
private theorem n4749_0_0j2 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t2
private theorem n4749_0_0j3 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t3
private theorem n4749_0_0j5 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t5
private theorem n4749_0_0j6 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4749_0_0v (fun _ => activeSpan127) n4749_0_0t6
private theorem n4749_0_0j7 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t7
private theorem n4749_0_0j8 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t8
private theorem n4749_0_0j9 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4749_0_0v (by simp) n4749_0_0t9
private theorem n4749_0_0j4 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4749_valid endpointValue4750_valid endpointPass4749_4
private theorem n4749_0_0j10 : SpanFeatureComponent (atomOwner ⟨4749,by decide⟩) 127 (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) (⟨452324717,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4749_valid endpointValue4750_valid endpointPass4749_10
theorem atomReplay4749 : Numerics.SpanFeatureBounds (atomOwner ⟨4749,by decide⟩) (atomSpan ⟨4749,by decide⟩) (atomLeft ⟨4749,by decide⟩) (atomRight ⟨4749,by decide⟩) := by
  have hs : atomSpan ⟨4749,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4749,by decide⟩ = (⟨1072163991,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4749,by decide⟩ = (⟨452324717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4749_0_0j0
  · exact n4749_0_0j1
  · exact n4749_0_0j2
  · exact n4749_0_0j3
  · exact n4749_0_0j4
  · exact n4749_0_0j5
  · exact n4749_0_0j6
  · exact n4749_0_0j7
  · exact n4749_0_0j8
  · exact n4749_0_0j9
  · exact n4749_0_0j10
private theorem n4750_0_0j0 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t0
private theorem n4750_0_0j1 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t1
private theorem n4750_0_0j2 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t2
private theorem n4750_0_0j3 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t3
private theorem n4750_0_0j5 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t5
private theorem n4750_0_0j6 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4750_0_0v (fun _ => activeSpan127) n4750_0_0t6
private theorem n4750_0_0j7 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t7
private theorem n4750_0_0j8 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t8
private theorem n4750_0_0j9 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4750_0_0v (by simp) n4750_0_0t9
private theorem n4750_0_0j4 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4750_valid endpointValue4751_valid endpointPass4750_4
private theorem n4750_0_0j10 : SpanFeatureComponent (atomOwner ⟨4750,by decide⟩) 127 (⟨452324717,707788800,by decide,by decide⟩ : ℚ) (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4750_valid endpointValue4751_valid endpointPass4750_10
theorem atomReplay4750 : Numerics.SpanFeatureBounds (atomOwner ⟨4750,by decide⟩) (atomSpan ⟨4750,by decide⟩) (atomLeft ⟨4750,by decide⟩) (atomRight ⟨4750,by decide⟩) := by
  have hs : atomSpan ⟨4750,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4750,by decide⟩ = (⟨452324717,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4750,by decide⟩ = (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4750_0_0j0
  · exact n4750_0_0j1
  · exact n4750_0_0j2
  · exact n4750_0_0j3
  · exact n4750_0_0j4
  · exact n4750_0_0j5
  · exact n4750_0_0j6
  · exact n4750_0_0j7
  · exact n4750_0_0j8
  · exact n4750_0_0j9
  · exact n4750_0_0j10
private theorem n4751_0_0j0 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t0
private theorem n4751_0_0j1 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t1
private theorem n4751_0_0j2 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t2
private theorem n4751_0_0j3 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t3
private theorem n4751_0_0j5 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t5
private theorem n4751_0_0j6 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4751_0_0v (fun _ => activeSpan127) n4751_0_0t6
private theorem n4751_0_0j7 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t7
private theorem n4751_0_0j8 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t8
private theorem n4751_0_0j9 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4751_0_0v (by simp) n4751_0_0t9
private theorem n4751_0_0j4 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4751_valid endpointValue4752_valid endpointPass4751_4
private theorem n4751_0_0j10 : SpanFeatureComponent (atomOwner ⟨4751,by decide⟩) 127 (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) (⟨134025403,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4751_valid endpointValue4752_valid endpointPass4751_10
theorem atomReplay4751 : Numerics.SpanFeatureBounds (atomOwner ⟨4751,by decide⟩) (atomSpan ⟨4751,by decide⟩) (atomLeft ⟨4751,by decide⟩) (atomRight ⟨4751,by decide⟩) := by
  have hs : atomSpan ⟨4751,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4751,by decide⟩ = (⟨28949134987,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4751,by decide⟩ = (⟨134025403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4751_0_0j0
  · exact n4751_0_0j1
  · exact n4751_0_0j2
  · exact n4751_0_0j3
  · exact n4751_0_0j4
  · exact n4751_0_0j5
  · exact n4751_0_0j6
  · exact n4751_0_0j7
  · exact n4751_0_0j8
  · exact n4751_0_0j9
  · exact n4751_0_0j10
private theorem n4752_0_0j0 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t0
private theorem n4752_0_0j1 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t1
private theorem n4752_0_0j2 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t2
private theorem n4752_0_0j3 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t3
private theorem n4752_0_0j5 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t5
private theorem n4752_0_0j6 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4752_0_0v (fun _ => activeSpan127) n4752_0_0t6
private theorem n4752_0_0j7 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t7
private theorem n4752_0_0j8 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t8
private theorem n4752_0_0j9 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4752_0_0v (by simp) n4752_0_0t9
private theorem n4752_0_0j4 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4752_valid endpointValue4753_valid endpointPass4752_4
private theorem n4752_0_0j10 : SpanFeatureComponent (atomOwner ⟨4752,by decide⟩) 127 (⟨134025403,209715200,by decide,by decide⟩ : ℚ) (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4752_valid endpointValue4753_valid endpointPass4752_10
theorem atomReplay4752 : Numerics.SpanFeatureBounds (atomOwner ⟨4752,by decide⟩) (atomSpan ⟨4752,by decide⟩) (atomLeft ⟨4752,by decide⟩) (atomRight ⟨4752,by decide⟩) := by
  have hs : atomSpan ⟨4752,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4752,by decide⟩ = (⟨134025403,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4752,by decide⟩ = (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4752_0_0j0
  · exact n4752_0_0j1
  · exact n4752_0_0j2
  · exact n4752_0_0j3
  · exact n4752_0_0j4
  · exact n4752_0_0j5
  · exact n4752_0_0j6
  · exact n4752_0_0j7
  · exact n4752_0_0j8
  · exact n4752_0_0j9
  · exact n4752_0_0j10
private theorem n4753_0_0j0 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t0
private theorem n4753_0_0j1 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t1
private theorem n4753_0_0j2 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t2
private theorem n4753_0_0j3 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t3
private theorem n4753_0_0j5 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t5
private theorem n4753_0_0j6 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4753_0_0v (fun _ => activeSpan127) n4753_0_0t6
private theorem n4753_0_0j7 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t7
private theorem n4753_0_0j8 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t8
private theorem n4753_0_0j9 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4753_0_0v (by simp) n4753_0_0t9
private theorem n4753_0_0j4 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4753_valid endpointValue4754_valid endpointPass4753_4
private theorem n4753_0_0j10 : SpanFeatureComponent (atomOwner ⟨4753,by decide⟩) 127 (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) (⟨7067917,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4753_valid endpointValue4754_valid endpointPass4753_10
theorem atomReplay4753 : Numerics.SpanFeatureBounds (atomOwner ⟨4753,by decide⟩) (atomSpan ⟨4753,by decide⟩) (atomLeft ⟨4753,by decide⟩) (atomRight ⟨4753,by decide⟩) := by
  have hs : atomSpan ⟨4753,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4753,by decide⟩ = (⟨5789967613,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4753,by decide⟩ = (⟨7067917,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4753_0_0j0
  · exact n4753_0_0j1
  · exact n4753_0_0j2
  · exact n4753_0_0j3
  · exact n4753_0_0j4
  · exact n4753_0_0j5
  · exact n4753_0_0j6
  · exact n4753_0_0j7
  · exact n4753_0_0j8
  · exact n4753_0_0j9
  · exact n4753_0_0j10
private theorem n4754_0_0j0 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t0
private theorem n4754_0_0j1 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t1
private theorem n4754_0_0j2 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t2
private theorem n4754_0_0j3 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t3
private theorem n4754_0_0j5 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t5
private theorem n4754_0_0j6 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4754_0_0v (fun _ => activeSpan127) n4754_0_0t6
private theorem n4754_0_0j7 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t7
private theorem n4754_0_0j8 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t8
private theorem n4754_0_0j9 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4754_0_0v (by simp) n4754_0_0t9
private theorem n4754_0_0j4 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4754_valid endpointValue4755_valid endpointPass4754_4
private theorem n4754_0_0j10 : SpanFeatureComponent (atomOwner ⟨4754,by decide⟩) 127 (⟨7067917,11059200,by decide,by decide⟩ : ℚ) (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4754_valid endpointValue4755_valid endpointPass4754_10
theorem atomReplay4754 : Numerics.SpanFeatureBounds (atomOwner ⟨4754,by decide⟩) (atomSpan ⟨4754,by decide⟩) (atomLeft ⟨4754,by decide⟩) (atomRight ⟨4754,by decide⟩) := by
  have hs : atomSpan ⟨4754,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4754,by decide⟩ = (⟨7067917,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4754,by decide⟩ = (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4754_0_0j0
  · exact n4754_0_0j1
  · exact n4754_0_0j2
  · exact n4754_0_0j3
  · exact n4754_0_0j4
  · exact n4754_0_0j5
  · exact n4754_0_0j6
  · exact n4754_0_0j7
  · exact n4754_0_0j8
  · exact n4754_0_0j9
  · exact n4754_0_0j10
private theorem n4755_0_0j0 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t0
private theorem n4755_0_0j1 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t1
private theorem n4755_0_0j2 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t2
private theorem n4755_0_0j3 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t3
private theorem n4755_0_0j5 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t5
private theorem n4755_0_0j6 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4755_0_0v (fun _ => activeSpan127) n4755_0_0t6
private theorem n4755_0_0j7 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t7
private theorem n4755_0_0j8 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t8
private theorem n4755_0_0j9 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4755_0_0v (by simp) n4755_0_0t9
private theorem n4755_0_0j4 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4755_valid endpointValue4756_valid endpointPass4755_4
private theorem n4755_0_0j10 : SpanFeatureComponent (atomOwner ⟨4755,by decide⟩) 127 (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4755_valid endpointValue4756_valid endpointPass4755_10
theorem atomReplay4755 : Numerics.SpanFeatureBounds (atomOwner ⟨4755,by decide⟩) (atomSpan ⟨4755,by decide⟩) (atomLeft ⟨4755,by decide⟩) (atomRight ⟨4755,by decide⟩) := by
  have hs : atomSpan ⟨4755,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4755,by decide⟩ = (⟨1072242109,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4755,by decide⟩ = (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4755_0_0j0
  · exact n4755_0_0j1
  · exact n4755_0_0j2
  · exact n4755_0_0j3
  · exact n4755_0_0j4
  · exact n4755_0_0j5
  · exact n4755_0_0j6
  · exact n4755_0_0j7
  · exact n4755_0_0j8
  · exact n4755_0_0j9
  · exact n4755_0_0j10
private theorem n4756_0_0j0 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t0
private theorem n4756_0_0j1 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t1
private theorem n4756_0_0j2 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t2
private theorem n4756_0_0j3 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t3
private theorem n4756_0_0j5 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t5
private theorem n4756_0_0j6 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4756_0_0v (fun _ => activeSpan127) n4756_0_0t6
private theorem n4756_0_0j7 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t7
private theorem n4756_0_0j8 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t8
private theorem n4756_0_0j9 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4756_0_0v (by simp) n4756_0_0t9
private theorem n4756_0_0j4 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4756_valid endpointValue4757_valid endpointPass4756_4
private theorem n4756_0_0j10 : SpanFeatureComponent (atomOwner ⟨4756,by decide⟩) 127 (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4756_valid endpointValue4757_valid endpointPass4756_10
theorem atomReplay4756 : Numerics.SpanFeatureBounds (atomOwner ⟨4756,by decide⟩) (atomSpan ⟨4756,by decide⟩) (atomLeft ⟨4756,by decide⟩) (atomRight ⟨4756,by decide⟩) := by
  have hs : atomSpan ⟨4756,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4756,by decide⟩ = (⟨3618860599,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4756,by decide⟩ = (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4756_0_0j0
  · exact n4756_0_0j1
  · exact n4756_0_0j2
  · exact n4756_0_0j3
  · exact n4756_0_0j4
  · exact n4756_0_0j5
  · exact n4756_0_0j6
  · exact n4756_0_0j7
  · exact n4756_0_0j8
  · exact n4756_0_0j9
  · exact n4756_0_0j10
private theorem n4757_0_0j0 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t0
private theorem n4757_0_0j1 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t1
private theorem n4757_0_0j2 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t2
private theorem n4757_0_0j3 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t3
private theorem n4757_0_0j5 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t5
private theorem n4757_0_0j6 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4757_0_0v (fun _ => activeSpan127) n4757_0_0t6
private theorem n4757_0_0j7 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t7
private theorem n4757_0_0j8 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t8
private theorem n4757_0_0j9 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4757_0_0v (by simp) n4757_0_0t9
private theorem n4757_0_0j4 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4757_valid endpointValue4758_valid endpointPass4757_4
private theorem n4757_0_0j10 : SpanFeatureComponent (atomOwner ⟨4757,by decide⟩) 127 (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) (⟨3350877,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4757_valid endpointValue4758_valid endpointPass4757_10
theorem atomReplay4757 : Numerics.SpanFeatureBounds (atomOwner ⟨4757,by decide⟩) (atomSpan ⟨4757,by decide⟩) (atomLeft ⟨4757,by decide⟩) (atomRight ⟨4757,by decide⟩) := by
  have hs : atomSpan ⟨4757,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4757,by decide⟩ = (⟨28951231573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4757,by decide⟩ = (⟨3350877,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4757_0_0j0
  · exact n4757_0_0j1
  · exact n4757_0_0j2
  · exact n4757_0_0j3
  · exact n4757_0_0j4
  · exact n4757_0_0j5
  · exact n4757_0_0j6
  · exact n4757_0_0j7
  · exact n4757_0_0j8
  · exact n4757_0_0j9
  · exact n4757_0_0j10
private theorem n4758_0_0j0 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t0
private theorem n4758_0_0j1 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t1
private theorem n4758_0_0j2 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t2
private theorem n4758_0_0j3 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t3
private theorem n4758_0_0j5 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t5
private theorem n4758_0_0j6 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4758_0_0v (fun _ => activeSpan127) n4758_0_0t6
private theorem n4758_0_0j7 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t7
private theorem n4758_0_0j8 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t8
private theorem n4758_0_0j9 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4758_0_0v (by simp) n4758_0_0t9
private theorem n4758_0_0j4 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4758_valid endpointValue4759_valid endpointPass4758_4
private theorem n4758_0_0j10 : SpanFeatureComponent (atomOwner ⟨4758,by decide⟩) 127 (⟨3350877,5242880,by decide,by decide⟩ : ℚ) (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4758_valid endpointValue4759_valid endpointPass4758_10
theorem atomReplay4758 : Numerics.SpanFeatureBounds (atomOwner ⟨4758,by decide⟩) (atomSpan ⟨4758,by decide⟩) (atomLeft ⟨4758,by decide⟩) (atomRight ⟨4758,by decide⟩) := by
  have hs : atomSpan ⟨4758,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4758,by decide⟩ = (⟨3350877,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4758,by decide⟩ = (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4758_0_0j0
  · exact n4758_0_0j1
  · exact n4758_0_0j2
  · exact n4758_0_0j3
  · exact n4758_0_0j4
  · exact n4758_0_0j5
  · exact n4758_0_0j6
  · exact n4758_0_0j7
  · exact n4758_0_0j8
  · exact n4758_0_0j9
  · exact n4758_0_0j10
private theorem n4759_0_0j0 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t0
private theorem n4759_0_0j1 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t1
private theorem n4759_0_0j2 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t2
private theorem n4759_0_0j3 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t3
private theorem n4759_0_0j5 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t5
private theorem n4759_0_0j6 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4759_0_0v (fun _ => activeSpan127) n4759_0_0t6
private theorem n4759_0_0j7 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t7
private theorem n4759_0_0j8 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t8
private theorem n4759_0_0j9 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4759_0_0v (by simp) n4759_0_0t9
private theorem n4759_0_0j4 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4759_valid endpointValue4760_valid endpointPass4759_4
private theorem n4759_0_0j10 : SpanFeatureComponent (atomOwner ⟨4759,by decide⟩) 127 (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4759_valid endpointValue4760_valid endpointPass4759_10
theorem atomReplay4759 : Numerics.SpanFeatureBounds (atomOwner ⟨4759,by decide⟩) (atomSpan ⟨4759,by decide⟩) (atomLeft ⟨4759,by decide⟩) (atomRight ⟨4759,by decide⟩) := by
  have hs : atomSpan ⟨4759,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4759,by decide⟩ = (⟨28951921907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4759,by decide⟩ = (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4759_0_0j0
  · exact n4759_0_0j1
  · exact n4759_0_0j2
  · exact n4759_0_0j3
  · exact n4759_0_0j4
  · exact n4759_0_0j5
  · exact n4759_0_0j6
  · exact n4759_0_0j7
  · exact n4759_0_0j8
  · exact n4759_0_0j9
  · exact n4759_0_0j10
private theorem n4760_0_0j0 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t0
private theorem n4760_0_0j1 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t1
private theorem n4760_0_0j2 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t2
private theorem n4760_0_0j3 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t3
private theorem n4760_0_0j5 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t5
private theorem n4760_0_0j6 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4760_0_0v (fun _ => activeSpan127) n4760_0_0t6
private theorem n4760_0_0j7 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t7
private theorem n4760_0_0j8 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t8
private theorem n4760_0_0j9 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4760_0_0v (by simp) n4760_0_0t9
private theorem n4760_0_0j4 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4760_valid endpointValue4761_valid endpointPass4760_4
private theorem n4760_0_0j10 : SpanFeatureComponent (atomOwner ⟨4760,by decide⟩) 127 (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4760_valid endpointValue4761_valid endpointPass4760_10
theorem atomReplay4760 : Numerics.SpanFeatureBounds (atomOwner ⟨4760,by decide⟩) (atomSpan ⟨4760,by decide⟩) (atomLeft ⟨4760,by decide⟩) (atomRight ⟨4760,by decide⟩) := by
  have hs : atomSpan ⟨4760,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4760,by decide⟩ = (⟨3619033181,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4760,by decide⟩ = (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4760_0_0j0
  · exact n4760_0_0j1
  · exact n4760_0_0j2
  · exact n4760_0_0j3
  · exact n4760_0_0j4
  · exact n4760_0_0j5
  · exact n4760_0_0j6
  · exact n4760_0_0j7
  · exact n4760_0_0j8
  · exact n4760_0_0j9
  · exact n4760_0_0j10
private theorem n4761_0_0j0 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t0
private theorem n4761_0_0j1 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t1
private theorem n4761_0_0j2 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t2
private theorem n4761_0_0j3 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t3
private theorem n4761_0_0j5 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t5
private theorem n4761_0_0j6 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4761_0_0v (fun _ => activeSpan127) n4761_0_0t6
private theorem n4761_0_0j7 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t7
private theorem n4761_0_0j8 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t8
private theorem n4761_0_0j9 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4761_0_0v (by simp) n4761_0_0t9
private theorem n4761_0_0j4 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4761_valid endpointValue4762_valid endpointPass4761_4
private theorem n4761_0_0j10 : SpanFeatureComponent (atomOwner ⟨4761,by decide⟩) 127 (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) (⟨56548729,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4761_valid endpointValue4762_valid endpointPass4761_10
theorem atomReplay4761 : Numerics.SpanFeatureBounds (atomOwner ⟨4761,by decide⟩) (atomSpan ⟨4761,by decide⟩) (atomLeft ⟨4761,by decide⟩) (atomRight ⟨4761,by decide⟩) := by
  have hs : atomSpan ⟨4761,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4761,by decide⟩ = (⟨1072318811,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4761,by decide⟩ = (⟨56548729,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4761_0_0j0
  · exact n4761_0_0j1
  · exact n4761_0_0j2
  · exact n4761_0_0j3
  · exact n4761_0_0j4
  · exact n4761_0_0j5
  · exact n4761_0_0j6
  · exact n4761_0_0j7
  · exact n4761_0_0j8
  · exact n4761_0_0j9
  · exact n4761_0_0j10
private theorem n4762_0_0j0 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t0
private theorem n4762_0_0j1 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t1
private theorem n4762_0_0j2 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t2
private theorem n4762_0_0j3 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t3
private theorem n4762_0_0j5 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t5
private theorem n4762_0_0j6 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4762_0_0v (fun _ => activeSpan127) n4762_0_0t6
private theorem n4762_0_0j7 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t7
private theorem n4762_0_0j8 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t8
private theorem n4762_0_0j9 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4762_0_0v (by simp) n4762_0_0t9
private theorem n4762_0_0j4 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4762_valid endpointValue4763_valid endpointPass4762_4
private theorem n4762_0_0j10 : SpanFeatureComponent (atomOwner ⟨4762,by decide⟩) 127 (⟨56548729,88473600,by decide,by decide⟩ : ℚ) (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4762_valid endpointValue4763_valid endpointPass4762_10
theorem atomReplay4762 : Numerics.SpanFeatureBounds (atomOwner ⟨4762,by decide⟩) (atomSpan ⟨4762,by decide⟩) (atomLeft ⟨4762,by decide⟩) (atomRight ⟨4762,by decide⟩) := by
  have hs : atomSpan ⟨4762,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4762,by decide⟩ = (⟨56548729,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4762,by decide⟩ = (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4762_0_0j0
  · exact n4762_0_0j1
  · exact n4762_0_0j2
  · exact n4762_0_0j3
  · exact n4762_0_0j4
  · exact n4762_0_0j5
  · exact n4762_0_0j6
  · exact n4762_0_0j7
  · exact n4762_0_0j8
  · exact n4762_0_0j9
  · exact n4762_0_0j10
private theorem n4763_0_0j0 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t0
private theorem n4763_0_0j1 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t1
private theorem n4763_0_0j2 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t2
private theorem n4763_0_0j3 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t3
private theorem n4763_0_0j5 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t5
private theorem n4763_0_0j6 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4763_0_0v (fun _ => activeSpan127) n4763_0_0t6
private theorem n4763_0_0j7 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t7
private theorem n4763_0_0j8 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t8
private theorem n4763_0_0j9 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4763_0_0v (by simp) n4763_0_0t9
private theorem n4763_0_0j4 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4763_valid endpointValue4764_valid endpointPass4763_4
private theorem n4763_0_0j10 : SpanFeatureComponent (atomOwner ⟨4763,by decide⟩) 127 (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) (⟨134044577,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4763_valid endpointValue4764_valid endpointPass4763_10
theorem atomReplay4763 : Numerics.SpanFeatureBounds (atomOwner ⟨4763,by decide⟩) (atomSpan ⟨4763,by decide⟩) (atomLeft ⟨4763,by decide⟩) (atomRight ⟨4763,by decide⟩) := by
  have hs : atomSpan ⟨4763,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4763,by decide⟩ = (⟨5790657899,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4763,by decide⟩ = (⟨134044577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4763_0_0j0
  · exact n4763_0_0j1
  · exact n4763_0_0j2
  · exact n4763_0_0j3
  · exact n4763_0_0j4
  · exact n4763_0_0j5
  · exact n4763_0_0j6
  · exact n4763_0_0j7
  · exact n4763_0_0j8
  · exact n4763_0_0j9
  · exact n4763_0_0j10
private theorem n4764_0_0j0 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t0
private theorem n4764_0_0j1 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t1
private theorem n4764_0_0j2 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t2
private theorem n4764_0_0j3 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t3
private theorem n4764_0_0j5 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t5
private theorem n4764_0_0j6 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4764_0_0v (fun _ => activeSpan127) n4764_0_0t6
private theorem n4764_0_0j7 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t7
private theorem n4764_0_0j8 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t8
private theorem n4764_0_0j9 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4764_0_0v (by simp) n4764_0_0t9
private theorem n4764_0_0j4 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4764_valid endpointValue4765_valid endpointPass4764_4
private theorem n4764_0_0j10 : SpanFeatureComponent (atomOwner ⟨4764,by decide⟩) 127 (⟨134044577,209715200,by decide,by decide⟩ : ℚ) (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4764_valid endpointValue4765_valid endpointPass4764_10
theorem atomReplay4764 : Numerics.SpanFeatureBounds (atomOwner ⟨4764,by decide⟩) (atomSpan ⟨4764,by decide⟩) (atomLeft ⟨4764,by decide⟩) (atomRight ⟨4764,by decide⟩) := by
  have hs : atomSpan ⟨4764,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4764,by decide⟩ = (⟨134044577,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4764,by decide⟩ = (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4764_0_0j0
  · exact n4764_0_0j1
  · exact n4764_0_0j2
  · exact n4764_0_0j3
  · exact n4764_0_0j4
  · exact n4764_0_0j5
  · exact n4764_0_0j6
  · exact n4764_0_0j7
  · exact n4764_0_0j8
  · exact n4764_0_0j9
  · exact n4764_0_0j10
private theorem n4765_0_0j0 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t0
private theorem n4765_0_0j1 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t1
private theorem n4765_0_0j2 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t2
private theorem n4765_0_0j3 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t3
private theorem n4765_0_0j5 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t5
private theorem n4765_0_0j6 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4765_0_0v (fun _ => activeSpan127) n4765_0_0t6
private theorem n4765_0_0j7 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t7
private theorem n4765_0_0j8 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t8
private theorem n4765_0_0j9 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4765_0_0v (by simp) n4765_0_0t9
private theorem n4765_0_0j4 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4765_valid endpointValue4766_valid endpointPass4765_4
private theorem n4765_0_0j10 : SpanFeatureComponent (atomOwner ⟨4765,by decide⟩) 127 (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) (⟨452410993,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4765_valid endpointValue4766_valid endpointPass4765_10
theorem atomReplay4765 : Numerics.SpanFeatureBounds (atomOwner ⟨4765,by decide⟩) (atomSpan ⟨4765,by decide⟩) (atomLeft ⟨4765,by decide⟩) (atomRight ⟨4765,by decide⟩) := by
  have hs : atomSpan ⟨4765,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4765,by decide⟩ = (⟨28953966653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4765,by decide⟩ = (⟨452410993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4765_0_0j0
  · exact n4765_0_0j1
  · exact n4765_0_0j2
  · exact n4765_0_0j3
  · exact n4765_0_0j4
  · exact n4765_0_0j5
  · exact n4765_0_0j6
  · exact n4765_0_0j7
  · exact n4765_0_0j8
  · exact n4765_0_0j9
  · exact n4765_0_0j10
private theorem n4766_0_0j0 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t0
private theorem n4766_0_0j1 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t1
private theorem n4766_0_0j2 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t2
private theorem n4766_0_0j3 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t3
private theorem n4766_0_0j5 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t5
private theorem n4766_0_0j6 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4766_0_0v (fun _ => activeSpan127) n4766_0_0t6
private theorem n4766_0_0j7 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t7
private theorem n4766_0_0j8 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t8
private theorem n4766_0_0j9 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4766_0_0v (by simp) n4766_0_0t9
private theorem n4766_0_0j4 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4766_valid endpointValue4767_valid endpointPass4766_4
private theorem n4766_0_0j10 : SpanFeatureComponent (atomOwner ⟨4766,by decide⟩) 127 (⟨452410993,707788800,by decide,by decide⟩ : ℚ) (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4766_valid endpointValue4767_valid endpointPass4766_10
theorem atomReplay4766 : Numerics.SpanFeatureBounds (atomOwner ⟨4766,by decide⟩) (atomSpan ⟨4766,by decide⟩) (atomLeft ⟨4766,by decide⟩) (atomRight ⟨4766,by decide⟩) := by
  have hs : atomSpan ⟨4766,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4766,by decide⟩ = (⟨452410993,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4766,by decide⟩ = (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4766_0_0j0
  · exact n4766_0_0j1
  · exact n4766_0_0j2
  · exact n4766_0_0j3
  · exact n4766_0_0j4
  · exact n4766_0_0j5
  · exact n4766_0_0j6
  · exact n4766_0_0j7
  · exact n4766_0_0j8
  · exact n4766_0_0j9
  · exact n4766_0_0j10
private theorem n4767_0_0j0 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t0
private theorem n4767_0_0j1 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t1
private theorem n4767_0_0j2 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t2
private theorem n4767_0_0j3 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t3
private theorem n4767_0_0j5 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t5
private theorem n4767_0_0j6 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4767_0_0v (fun _ => activeSpan127) n4767_0_0t6
private theorem n4767_0_0j7 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t7
private theorem n4767_0_0j8 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t8
private theorem n4767_0_0j9 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4767_0_0v (by simp) n4767_0_0t9
private theorem n4767_0_0j4 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4767_valid endpointValue4768_valid endpointPass4767_4
private theorem n4767_0_0j10 : SpanFeatureComponent (atomOwner ⟨4767,by decide⟩) 127 (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4767_valid endpointValue4768_valid endpointPass4767_10
theorem atomReplay4767 : Numerics.SpanFeatureBounds (atomOwner ⟨4767,by decide⟩) (atomSpan ⟨4767,by decide⟩) (atomLeft ⟨4767,by decide⟩) (atomRight ⟨4767,by decide⟩) := by
  have hs : atomSpan ⟨4767,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4767,by decide⟩ = (⟨1072394049,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4767,by decide⟩ = (⟨723874349,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4767_0_0j0
  · exact n4767_0_0j1
  · exact n4767_0_0j2
  · exact n4767_0_0j3
  · exact n4767_0_0j4
  · exact n4767_0_0j5
  · exact n4767_0_0j6
  · exact n4767_0_0j7
  · exact n4767_0_0j8
  · exact n4767_0_0j9
  · exact n4767_0_0j10

theorem replayPart148 : CoversIndices AtomReplayed 4736 4768 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4736 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4736
  · intro h
    exact atomReplay4737
  · intro h
    exact atomReplay4738
  · intro h
    exact atomReplay4739
  · intro h
    exact atomReplay4740
  · intro h
    exact atomReplay4741
  · intro h
    exact atomReplay4742
  · intro h
    exact atomReplay4743
  · intro h
    exact atomReplay4744
  · intro h
    exact atomReplay4745
  · intro h
    exact atomReplay4746
  · intro h
    exact atomReplay4747
  · intro h
    exact atomReplay4748
  · intro h
    exact atomReplay4749
  · intro h
    exact atomReplay4750
  · intro h
    exact atomReplay4751
  · intro h
    exact atomReplay4752
  · intro h
    exact atomReplay4753
  · intro h
    exact atomReplay4754
  · intro h
    exact atomReplay4755
  · intro h
    exact atomReplay4756
  · intro h
    exact atomReplay4757
  · intro h
    exact atomReplay4758
  · intro h
    exact atomReplay4759
  · intro h
    exact atomReplay4760
  · intro h
    exact atomReplay4761
  · intro h
    exact atomReplay4762
  · intro h
    exact atomReplay4763
  · intro h
    exact atomReplay4764
  · intro h
    exact atomReplay4765
  · intro h
    exact atomReplay4766
  · intro h
    exact atomReplay4767
end Frankl.CertificateFeature
