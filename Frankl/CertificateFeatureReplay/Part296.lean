import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part296
import Frankl.CertificateFeatureReplay.Part294
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9472_0_0j0 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t0
private theorem n9472_0_0j1 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t1
private theorem n9472_0_0j2 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t2
private theorem n9472_0_0j3 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t3
private theorem n9472_0_0j5 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t5
private theorem n9472_0_0j6 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9472_0_0v (fun _ => activeSpan135) n9472_0_0t6
private theorem n9472_0_0j7 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t7
private theorem n9472_0_0j8 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t8
private theorem n9472_0_0j9 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9472_0_0v (by simp) n9472_0_0t9
private theorem n9472_0_0j4 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9472_valid endpointValue9473_valid endpointPass9472_4
private theorem n9472_0_0j10 : SpanFeatureComponent (atomOwner ⟨9472,by decide⟩) 135 (⟨12003113,17694720,by decide,by decide⟩ : ℚ) (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9472_valid endpointValue9473_valid endpointPass9472_10
theorem atomReplay9472 : Numerics.SpanFeatureBounds (atomOwner ⟨9472,by decide⟩) (atomSpan ⟨9472,by decide⟩) (atomLeft ⟨9472,by decide⟩) (atomRight ⟨9472,by decide⟩) := by
  have hs : atomSpan ⟨9472,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9472,by decide⟩ = (⟨12003113,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9472,by decide⟩ = (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9472_0_0j0
  · exact n9472_0_0j1
  · exact n9472_0_0j2
  · exact n9472_0_0j3
  · exact n9472_0_0j4
  · exact n9472_0_0j5
  · exact n9472_0_0j6
  · exact n9472_0_0j7
  · exact n9472_0_0j8
  · exact n9472_0_0j9
  · exact n9472_0_0j10
private theorem n9473_0_0j0 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t0
private theorem n9473_0_0j1 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t1
private theorem n9473_0_0j2 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t2
private theorem n9473_0_0j3 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t3
private theorem n9473_0_0j5 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t5
private theorem n9473_0_0j6 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9473_0_0v (fun _ => activeSpan135) n9473_0_0t6
private theorem n9473_0_0j7 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t7
private theorem n9473_0_0j8 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t8
private theorem n9473_0_0j9 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9473_0_0v (by simp) n9473_0_0t9
private theorem n9473_0_0j4 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9473_valid endpointValue9474_valid endpointPass9473_4
private theorem n9473_0_0j10 : SpanFeatureComponent (atomOwner ⟨9473,by decide⟩) 135 (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) (⟨142262993,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9473_valid endpointValue9474_valid endpointPass9473_10
theorem atomReplay9473 : Numerics.SpanFeatureBounds (atomOwner ⟨9473,by decide⟩) (atomSpan ⟨9473,by decide⟩) (atomLeft ⟨9473,by decide⟩) (atomRight ⟨9473,by decide⟩) := by
  have hs : atomSpan ⟨9473,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9473,by decide⟩ = (⟨30728388151,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9473,by decide⟩ = (⟨142262993,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9473_0_0j0
  · exact n9473_0_0j1
  · exact n9473_0_0j2
  · exact n9473_0_0j3
  · exact n9473_0_0j4
  · exact n9473_0_0j5
  · exact n9473_0_0j6
  · exact n9473_0_0j7
  · exact n9473_0_0j8
  · exact n9473_0_0j9
  · exact n9473_0_0j10
private theorem n9474_0_0j0 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t0
private theorem n9474_0_0j1 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t1
private theorem n9474_0_0j2 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t2
private theorem n9474_0_0j3 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t3
private theorem n9474_0_0j5 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t5
private theorem n9474_0_0j6 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9474_0_0v (fun _ => activeSpan135) n9474_0_0t6
private theorem n9474_0_0j7 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t7
private theorem n9474_0_0j8 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t8
private theorem n9474_0_0j9 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9474_0_0v (by simp) n9474_0_0t9
private theorem n9474_0_0j4 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9474_valid endpointValue9475_valid endpointPass9474_4
private theorem n9474_0_0j10 : SpanFeatureComponent (atomOwner ⟨9474,by decide⟩) 135 (⟨142262993,209715200,by decide,by decide⟩ : ℚ) (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9474_valid endpointValue9475_valid endpointPass9474_10
theorem atomReplay9474 : Numerics.SpanFeatureBounds (atomOwner ⟨9474,by decide⟩) (atomSpan ⟨9474,by decide⟩) (atomLeft ⟨9474,by decide⟩) (atomRight ⟨9474,by decide⟩) := by
  have hs : atomSpan ⟨9474,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9474,by decide⟩ = (⟨142262993,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9474,by decide⟩ = (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9474_0_0j0
  · exact n9474_0_0j1
  · exact n9474_0_0j2
  · exact n9474_0_0j3
  · exact n9474_0_0j4
  · exact n9474_0_0j5
  · exact n9474_0_0j6
  · exact n9474_0_0j7
  · exact n9474_0_0j8
  · exact n9474_0_0j9
  · exact n9474_0_0j10
private theorem n9475_0_0j0 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t0
private theorem n9475_0_0j1 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t1
private theorem n9475_0_0j2 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t2
private theorem n9475_0_0j3 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t3
private theorem n9475_0_0j5 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t5
private theorem n9475_0_0j6 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9475_0_0v (fun _ => activeSpan135) n9475_0_0t6
private theorem n9475_0_0j7 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t7
private theorem n9475_0_0j8 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t8
private theorem n9475_0_0j9 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9475_0_0v (by simp) n9475_0_0t9
private theorem n9475_0_0j4 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9475_valid endpointValue9476_valid endpointPass9475_4
private theorem n9475_0_0j10 : SpanFeatureComponent (atomOwner ⟨9475,by decide⟩) 135 (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) (⟨480150649,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9475_valid endpointValue9476_valid endpointPass9475_10
theorem atomReplay9475 : Numerics.SpanFeatureBounds (atomOwner ⟨9475,by decide⟩) (atomSpan ⟨9475,by decide⟩) (atomLeft ⟨9475,by decide⟩) (atomRight ⟨9475,by decide⟩) := by
  have hs : atomSpan ⟨9475,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9475,by decide⟩ = (⟨6145844857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9475,by decide⟩ = (⟨480150649,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9475_0_0j0
  · exact n9475_0_0j1
  · exact n9475_0_0j2
  · exact n9475_0_0j3
  · exact n9475_0_0j4
  · exact n9475_0_0j5
  · exact n9475_0_0j6
  · exact n9475_0_0j7
  · exact n9475_0_0j8
  · exact n9475_0_0j9
  · exact n9475_0_0j10
private theorem n9476_0_0j0 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t0
private theorem n9476_0_0j1 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t1
private theorem n9476_0_0j2 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t2
private theorem n9476_0_0j3 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t3
private theorem n9476_0_0j5 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t5
private theorem n9476_0_0j6 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9476_0_0v (fun _ => activeSpan135) n9476_0_0t6
private theorem n9476_0_0j7 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t7
private theorem n9476_0_0j8 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t8
private theorem n9476_0_0j9 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9476_0_0v (by simp) n9476_0_0t9
private theorem n9476_0_0j4 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9476_valid endpointValue9477_valid endpointPass9476_4
private theorem n9476_0_0j10 : SpanFeatureComponent (atomOwner ⟨9476,by decide⟩) 135 (⟨480150649,707788800,by decide,by decide⟩ : ℚ) (⟨227630061,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9476_valid endpointValue9477_valid endpointPass9476_10
theorem atomReplay9476 : Numerics.SpanFeatureBounds (atomOwner ⟨9476,by decide⟩) (atomSpan ⟨9476,by decide⟩) (atomLeft ⟨9476,by decide⟩) (atomRight ⟨9476,by decide⟩) := by
  have hs : atomSpan ⟨9476,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9476,by decide⟩ = (⟨480150649,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9476,by decide⟩ = (⟨227630061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9476_0_0j0
  · exact n9476_0_0j1
  · exact n9476_0_0j2
  · exact n9476_0_0j3
  · exact n9476_0_0j4
  · exact n9476_0_0j5
  · exact n9476_0_0j6
  · exact n9476_0_0j7
  · exact n9476_0_0j8
  · exact n9476_0_0j9
  · exact n9476_0_0j10
private theorem n9477_0_0j0 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t0
private theorem n9477_0_0j1 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t1
private theorem n9477_0_0j2 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t2
private theorem n9477_0_0j3 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t3
private theorem n9477_0_0j5 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t5
private theorem n9477_0_0j6 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9477_0_0v (fun _ => activeSpan135) n9477_0_0t6
private theorem n9477_0_0j7 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t7
private theorem n9477_0_0j8 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t8
private theorem n9477_0_0j9 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9477_0_0v (by simp) n9477_0_0t9
private theorem n9477_0_0j4 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9477_valid endpointValue9478_valid endpointPass9477_4
private theorem n9477_0_0j10 : SpanFeatureComponent (atomOwner ⟨9477,by decide⟩) 135 (⟨227630061,335544320,by decide,by decide⟩ : ℚ) (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9477_valid endpointValue9478_valid endpointPass9477_10
theorem atomReplay9477 : Numerics.SpanFeatureBounds (atomOwner ⟨9477,by decide⟩) (atomSpan ⟨9477,by decide⟩) (atomLeft ⟨9477,by decide⟩) (atomRight ⟨9477,by decide⟩) := by
  have hs : atomSpan ⟨9477,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9477,by decide⟩ = (⟨227630061,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9477,by decide⟩ = (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9477_0_0j0
  · exact n9477_0_0j1
  · exact n9477_0_0j2
  · exact n9477_0_0j3
  · exact n9477_0_0j4
  · exact n9477_0_0j5
  · exact n9477_0_0j6
  · exact n9477_0_0j7
  · exact n9477_0_0j8
  · exact n9477_0_0j9
  · exact n9477_0_0j10
private theorem n9478_0_0j0 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t0
private theorem n9478_0_0j1 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t1
private theorem n9478_0_0j2 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t2
private theorem n9478_0_0j3 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t3
private theorem n9478_0_0j5 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t5
private theorem n9478_0_0j6 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9478_0_0v (fun _ => activeSpan135) n9478_0_0t6
private theorem n9478_0_0j7 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t7
private theorem n9478_0_0j8 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t8
private theorem n9478_0_0j9 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9478_0_0v (by simp) n9478_0_0t9
private theorem n9478_0_0j4 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9478_valid endpointValue9479_valid endpointPass9478_4
private theorem n9478_0_0j10 : SpanFeatureComponent (atomOwner ⟨9478,by decide⟩) 135 (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9478_valid endpointValue9479_valid endpointPass9478_10
theorem atomReplay9478 : Numerics.SpanFeatureBounds (atomOwner ⟨9478,by decide⟩) (atomSpan ⟨9478,by decide⟩) (atomLeft ⟨9478,by decide⟩) (atomRight ⟨9478,by decide⟩) := by
  have hs : atomSpan ⟨9478,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9478,by decide⟩ = (⟨3841309297,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9478,by decide⟩ = (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9478_0_0j0
  · exact n9478_0_0j1
  · exact n9478_0_0j2
  · exact n9478_0_0j3
  · exact n9478_0_0j4
  · exact n9478_0_0j5
  · exact n9478_0_0j6
  · exact n9478_0_0j7
  · exact n9478_0_0j8
  · exact n9478_0_0j9
  · exact n9478_0_0j10
private theorem n9479_0_0j0 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t0
private theorem n9479_0_0j1 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t1
private theorem n9479_0_0j2 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t2
private theorem n9479_0_0j3 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t3
private theorem n9479_0_0j5 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t5
private theorem n9479_0_0j6 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9479_0_0v (fun _ => activeSpan135) n9479_0_0t6
private theorem n9479_0_0j7 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t7
private theorem n9479_0_0j8 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t8
private theorem n9479_0_0j9 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9479_0_0v (by simp) n9479_0_0t9
private theorem n9479_0_0j4 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9479_valid endpointValue9480_valid endpointPass9479_4
private theorem n9479_0_0j10 : SpanFeatureComponent (atomOwner ⟨9479,by decide⟩) 135 (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) (⟨6947,10240,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9479_valid endpointValue9480_valid endpointPass9479_10
theorem atomReplay9479 : Numerics.SpanFeatureBounds (atomOwner ⟨9479,by decide⟩) (atomSpan ⟨9479,by decide⟩) (atomLeft ⟨9479,by decide⟩) (atomRight ⟨9479,by decide⟩) := by
  have hs : atomSpan ⟨9479,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9479,by decide⟩ = (⟨30730889953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9479,by decide⟩ = (⟨6947,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9479_0_0j0
  · exact n9479_0_0j1
  · exact n9479_0_0j2
  · exact n9479_0_0j3
  · exact n9479_0_0j4
  · exact n9479_0_0j5
  · exact n9479_0_0j6
  · exact n9479_0_0j7
  · exact n9479_0_0j8
  · exact n9479_0_0j9
  · exact n9479_0_0j10
private theorem n9480_0_0j0 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t0
private theorem n9480_0_0j1 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t1
private theorem n9480_0_0j2 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t2
private theorem n9480_0_0j3 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t3
private theorem n9480_0_0j5 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t5
private theorem n9480_0_0j6 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9480_0_0v (fun _ => activeSpan135) n9480_0_0t6
private theorem n9480_0_0j7 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t7
private theorem n9480_0_0j8 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t8
private theorem n9480_0_0j9 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9480_0_0v (by simp) n9480_0_0t9
private theorem n9480_0_0j4 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9480_valid endpointValue9481_valid endpointPass9480_4
private theorem n9480_0_0j10 : SpanFeatureComponent (atomOwner ⟨9480,by decide⟩) 135 (⟨6947,10240,by decide,by decide⟩ : ℚ) (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9480_valid endpointValue9481_valid endpointPass9480_10
theorem atomReplay9480 : Numerics.SpanFeatureBounds (atomOwner ⟨9480,by decide⟩) (atomSpan ⟨9480,by decide⟩) (atomLeft ⟨9480,by decide⟩) (atomRight ⟨9480,by decide⟩) := by
  have hs : atomSpan ⟨9480,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9480,by decide⟩ = (⟨6947,10240,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9480,by decide⟩ = (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9480_0_0j0
  · exact n9480_0_0j1
  · exact n9480_0_0j2
  · exact n9480_0_0j3
  · exact n9480_0_0j4
  · exact n9480_0_0j5
  · exact n9480_0_0j6
  · exact n9480_0_0j7
  · exact n9480_0_0j8
  · exact n9480_0_0j9
  · exact n9480_0_0j10
private theorem n9481_0_0j0 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t0
private theorem n9481_0_0j1 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t1
private theorem n9481_0_0j2 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t2
private theorem n9481_0_0j3 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t3
private theorem n9481_0_0j5 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t5
private theorem n9481_0_0j6 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9481_0_0v (fun _ => activeSpan135) n9481_0_0t6
private theorem n9481_0_0j7 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t7
private theorem n9481_0_0j8 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t8
private theorem n9481_0_0j9 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9481_0_0v (by simp) n9481_0_0t9
private theorem n9481_0_0j4 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9481_valid endpointValue9482_valid endpointPass9481_4
private theorem n9481_0_0j10 : SpanFeatureComponent (atomOwner ⟨9481,by decide⟩) 135 (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9481_valid endpointValue9482_valid endpointPass9481_10
theorem atomReplay9481 : Numerics.SpanFeatureBounds (atomOwner ⟨9481,by decide⟩) (atomSpan ⟨9481,by decide⟩) (atomLeft ⟨9481,by decide⟩) (atomRight ⟨9481,by decide⟩) := by
  have hs : atomSpan ⟨9481,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9481,by decide⟩ = (⟨30731719391,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9481,by decide⟩ = (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9481_0_0j0
  · exact n9481_0_0j1
  · exact n9481_0_0j2
  · exact n9481_0_0j3
  · exact n9481_0_0j4
  · exact n9481_0_0j5
  · exact n9481_0_0j6
  · exact n9481_0_0j7
  · exact n9481_0_0j8
  · exact n9481_0_0j9
  · exact n9481_0_0j10
private theorem n9482_0_0j0 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t0
private theorem n9482_0_0j1 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t1
private theorem n9482_0_0j2 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t2
private theorem n9482_0_0j3 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t3
private theorem n9482_0_0j5 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t5
private theorem n9482_0_0j6 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9482_0_0v (fun _ => activeSpan135) n9482_0_0t6
private theorem n9482_0_0j7 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t7
private theorem n9482_0_0j8 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t8
private theorem n9482_0_0j9 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9482_0_0v (by simp) n9482_0_0t9
private theorem n9482_0_0j4 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9482_valid endpointValue9483_valid endpointPass9482_4
private theorem n9482_0_0j10 : SpanFeatureComponent (atomOwner ⟨9482,by decide⟩) 135 (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9482_valid endpointValue9483_valid endpointPass9482_10
theorem atomReplay9482 : Numerics.SpanFeatureBounds (atomOwner ⟨9482,by decide⟩) (atomSpan ⟨9482,by decide⟩) (atomLeft ⟨9482,by decide⟩) (atomRight ⟨9482,by decide⟩) := by
  have hs : atomSpan ⟨9482,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9482,by decide⟩ = (⟨768303331,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9482,by decide⟩ = (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9482_0_0j0
  · exact n9482_0_0j1
  · exact n9482_0_0j2
  · exact n9482_0_0j3
  · exact n9482_0_0j4
  · exact n9482_0_0j5
  · exact n9482_0_0j6
  · exact n9482_0_0j7
  · exact n9482_0_0j8
  · exact n9482_0_0j9
  · exact n9482_0_0j10
private theorem n9483_0_0j0 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t0
private theorem n9483_0_0j1 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t1
private theorem n9483_0_0j2 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t2
private theorem n9483_0_0j3 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t3
private theorem n9483_0_0j5 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t5
private theorem n9483_0_0j6 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9483_0_0v (fun _ => activeSpan135) n9483_0_0t6
private theorem n9483_0_0j7 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t7
private theorem n9483_0_0j8 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t8
private theorem n9483_0_0j9 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9483_0_0v (by simp) n9483_0_0t9
private theorem n9483_0_0j4 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9483_valid endpointValue9484_valid endpointPass9483_4
private theorem n9483_0_0j10 : SpanFeatureComponent (atomOwner ⟨9483,by decide⟩) 135 (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) (⟨480202487,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9483_valid endpointValue9484_valid endpointPass9483_10
theorem atomReplay9483 : Numerics.SpanFeatureBounds (atomOwner ⟨9483,by decide⟩) (atomSpan ⟨9483,by decide⟩) (atomLeft ⟨9483,by decide⟩) (atomRight ⟨9483,by decide⟩) := by
  have hs : atomSpan ⟨9483,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9483,by decide⟩ = (⟨1138242463,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9483,by decide⟩ = (⟨480202487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9483_0_0j0
  · exact n9483_0_0j1
  · exact n9483_0_0j2
  · exact n9483_0_0j3
  · exact n9483_0_0j4
  · exact n9483_0_0j5
  · exact n9483_0_0j6
  · exact n9483_0_0j7
  · exact n9483_0_0j8
  · exact n9483_0_0j9
  · exact n9483_0_0j10
private theorem n9484_0_0j0 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t0
private theorem n9484_0_0j1 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t1
private theorem n9484_0_0j2 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t2
private theorem n9484_0_0j3 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t3
private theorem n9484_0_0j5 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t5
private theorem n9484_0_0j6 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9484_0_0v (fun _ => activeSpan135) n9484_0_0t6
private theorem n9484_0_0j7 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t7
private theorem n9484_0_0j8 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t8
private theorem n9484_0_0j9 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9484_0_0v (by simp) n9484_0_0t9
private theorem n9484_0_0j4 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9484_valid endpointValue9485_valid endpointPass9484_4
private theorem n9484_0_0j10 : SpanFeatureComponent (atomOwner ⟨9484,by decide⟩) 135 (⟨480202487,707788800,by decide,by decide⟩ : ℚ) (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9484_valid endpointValue9485_valid endpointPass9484_10
theorem atomReplay9484 : Numerics.SpanFeatureBounds (atomOwner ⟨9484,by decide⟩) (atomSpan ⟨9484,by decide⟩) (atomLeft ⟨9484,by decide⟩) (atomRight ⟨9484,by decide⟩) := by
  have hs : atomSpan ⟨9484,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9484,by decide⟩ = (⟨480202487,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9484,by decide⟩ = (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9484_0_0j0
  · exact n9484_0_0j1
  · exact n9484_0_0j2
  · exact n9484_0_0j3
  · exact n9484_0_0j4
  · exact n9484_0_0j5
  · exact n9484_0_0j6
  · exact n9484_0_0j7
  · exact n9484_0_0j8
  · exact n9484_0_0j9
  · exact n9484_0_0j10
private theorem n9485_0_0j0 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t0
private theorem n9485_0_0j1 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t1
private theorem n9485_0_0j2 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t2
private theorem n9485_0_0j3 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t3
private theorem n9485_0_0j5 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t5
private theorem n9485_0_0j6 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9485_0_0v (fun _ => activeSpan135) n9485_0_0t6
private theorem n9485_0_0j7 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t7
private theorem n9485_0_0j8 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t8
private theorem n9485_0_0j9 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9485_0_0v (by simp) n9485_0_0t9
private theorem n9485_0_0j4 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9485_valid endpointValue9486_valid endpointPass9485_4
private theorem n9485_0_0j10 : SpanFeatureComponent (atomOwner ⟨9485,by decide⟩) 135 (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) (⟨142286031,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9485_valid endpointValue9486_valid endpointPass9485_10
theorem atomReplay9485 : Numerics.SpanFeatureBounds (atomOwner ⟨9485,by decide⟩) (atomSpan ⟨9485,by decide⟩) (atomLeft ⟨9485,by decide⟩) (atomRight ⟨9485,by decide⟩) := by
  have hs : atomSpan ⟨9485,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9485,by decide⟩ = (⟨6146674247,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9485,by decide⟩ = (⟨142286031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9485_0_0j0
  · exact n9485_0_0j1
  · exact n9485_0_0j2
  · exact n9485_0_0j3
  · exact n9485_0_0j4
  · exact n9485_0_0j5
  · exact n9485_0_0j6
  · exact n9485_0_0j7
  · exact n9485_0_0j8
  · exact n9485_0_0j9
  · exact n9485_0_0j10
private theorem n9486_0_0j0 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t0
private theorem n9486_0_0j1 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t1
private theorem n9486_0_0j2 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t2
private theorem n9486_0_0j3 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t3
private theorem n9486_0_0j5 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t5
private theorem n9486_0_0j6 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9486_0_0v (fun _ => activeSpan135) n9486_0_0t6
private theorem n9486_0_0j7 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t7
private theorem n9486_0_0j8 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t8
private theorem n9486_0_0j9 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9486_0_0v (by simp) n9486_0_0t9
private theorem n9486_0_0j4 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9486_valid endpointValue9487_valid endpointPass9486_4
private theorem n9486_0_0j10 : SpanFeatureComponent (atomOwner ⟨9486,by decide⟩) 135 (⟨142286031,209715200,by decide,by decide⟩ : ℚ) (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9486_valid endpointValue9487_valid endpointPass9486_10
theorem atomReplay9486 : Numerics.SpanFeatureBounds (atomOwner ⟨9486,by decide⟩) (atomSpan ⟨9486,by decide⟩) (atomLeft ⟨9486,by decide⟩) (atomRight ⟨9486,by decide⟩) := by
  have hs : atomSpan ⟨9486,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9486,by decide⟩ = (⟨142286031,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9486,by decide⟩ = (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9486_0_0j0
  · exact n9486_0_0j1
  · exact n9486_0_0j2
  · exact n9486_0_0j3
  · exact n9486_0_0j4
  · exact n9486_0_0j5
  · exact n9486_0_0j6
  · exact n9486_0_0j7
  · exact n9486_0_0j8
  · exact n9486_0_0j9
  · exact n9486_0_0j10
private theorem n9487_0_0j0 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t0
private theorem n9487_0_0j1 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t1
private theorem n9487_0_0j2 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t2
private theorem n9487_0_0j3 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t3
private theorem n9487_0_0j5 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t5
private theorem n9487_0_0j6 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9487_0_0v (fun _ => activeSpan135) n9487_0_0t6
private theorem n9487_0_0j7 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t7
private theorem n9487_0_0j8 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t8
private theorem n9487_0_0j9 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9487_0_0v (by simp) n9487_0_0t9
private theorem n9487_0_0j4 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9487_valid endpointValue9488_valid endpointPass9487_4
private theorem n9487_0_0j10 : SpanFeatureComponent (atomOwner ⟨9487,by decide⟩) 135 (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) (⟨60028523,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9487_valid endpointValue9488_valid endpointPass9487_10
theorem atomReplay9487 : Numerics.SpanFeatureBounds (atomOwner ⟨9487,by decide⟩) (atomSpan ⟨9487,by decide⟩) (atomLeft ⟨9487,by decide⟩) (atomRight ⟨9487,by decide⟩) := by
  have hs : atomSpan ⟨9487,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9487,by decide⟩ = (⟨6146838709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9487,by decide⟩ = (⟨60028523,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9487_0_0j0
  · exact n9487_0_0j1
  · exact n9487_0_0j2
  · exact n9487_0_0j3
  · exact n9487_0_0j4
  · exact n9487_0_0j5
  · exact n9487_0_0j6
  · exact n9487_0_0j7
  · exact n9487_0_0j8
  · exact n9487_0_0j9
  · exact n9487_0_0j10
private theorem n9488_0_0j0 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t0
private theorem n9488_0_0j1 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t1
private theorem n9488_0_0j2 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t2
private theorem n9488_0_0j3 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t3
private theorem n9488_0_0j5 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t5
private theorem n9488_0_0j6 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9488_0_0v (fun _ => activeSpan135) n9488_0_0t6
private theorem n9488_0_0j7 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t7
private theorem n9488_0_0j8 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t8
private theorem n9488_0_0j9 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9488_0_0v (by simp) n9488_0_0t9
private theorem n9488_0_0j4 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9488_valid endpointValue9489_valid endpointPass9488_4
private theorem n9488_0_0j10 : SpanFeatureComponent (atomOwner ⟨9488,by decide⟩) 135 (⟨60028523,88473600,by decide,by decide⟩ : ℚ) (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9488_valid endpointValue9489_valid endpointPass9488_10
theorem atomReplay9488 : Numerics.SpanFeatureBounds (atomOwner ⟨9488,by decide⟩) (atomSpan ⟨9488,by decide⟩) (atomLeft ⟨9488,by decide⟩) (atomRight ⟨9488,by decide⟩) := by
  have hs : atomSpan ⟨9488,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9488,by decide⟩ = (⟨60028523,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9488,by decide⟩ = (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9488_0_0j0
  · exact n9488_0_0j1
  · exact n9488_0_0j2
  · exact n9488_0_0j3
  · exact n9488_0_0j4
  · exact n9488_0_0j5
  · exact n9488_0_0j6
  · exact n9488_0_0j7
  · exact n9488_0_0j8
  · exact n9488_0_0j9
  · exact n9488_0_0j10
private theorem n9489_0_0j0 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t0
private theorem n9489_0_0j1 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t1
private theorem n9489_0_0j2 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t2
private theorem n9489_0_0j3 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t3
private theorem n9489_0_0j5 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t5
private theorem n9489_0_0j6 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9489_0_0v (fun _ => activeSpan135) n9489_0_0t6
private theorem n9489_0_0j7 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t7
private theorem n9489_0_0j8 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t8
private theorem n9489_0_0j9 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9489_0_0v (by simp) n9489_0_0t9
private theorem n9489_0_0j4 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9489_valid endpointValue9490_valid endpointPass9489_4
private theorem n9489_0_0j10 : SpanFeatureComponent (atomOwner ⟨9489,by decide⟩) 135 (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9489_valid endpointValue9490_valid endpointPass9489_10
theorem atomReplay9489 : Numerics.SpanFeatureBounds (atomOwner ⟨9489,by decide⟩) (atomSpan ⟨9489,by decide⟩) (atomLeft ⟨9489,by decide⟩) (atomRight ⟨9489,by decide⟩) := by
  have hs : atomSpan ⟨9489,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9489,by decide⟩ = (⟨1138333829,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9489,by decide⟩ = (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9489_0_0j0
  · exact n9489_0_0j1
  · exact n9489_0_0j2
  · exact n9489_0_0j3
  · exact n9489_0_0j4
  · exact n9489_0_0j5
  · exact n9489_0_0j6
  · exact n9489_0_0j7
  · exact n9489_0_0j8
  · exact n9489_0_0j9
  · exact n9489_0_0j10
private theorem n9490_0_0j0 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t0
private theorem n9490_0_0j1 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t1
private theorem n9490_0_0j2 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t2
private theorem n9490_0_0j3 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t3
private theorem n9490_0_0j5 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t5
private theorem n9490_0_0j6 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9490_0_0v (fun _ => activeSpan135) n9490_0_0t6
private theorem n9490_0_0j7 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t7
private theorem n9490_0_0j8 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t8
private theorem n9490_0_0j9 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9490_0_0v (by simp) n9490_0_0t9
private theorem n9490_0_0j4 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9490_valid endpointValue9491_valid endpointPass9490_4
private theorem n9490_0_0j10 : SpanFeatureComponent (atomOwner ⟨9490,by decide⟩) 135 (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9490_valid endpointValue9491_valid endpointPass9490_10
theorem atomReplay9490 : Numerics.SpanFeatureBounds (atomOwner ⟨9490,by decide⟩) (atomSpan ⟨9490,by decide⟩) (atomLeft ⟨9490,by decide⟩) (atomRight ⟨9490,by decide⟩) := by
  have hs : atomSpan ⟨9490,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9490,by decide⟩ = (⟨768385559,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9490,by decide⟩ = (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9490_0_0j0
  · exact n9490_0_0j1
  · exact n9490_0_0j2
  · exact n9490_0_0j3
  · exact n9490_0_0j4
  · exact n9490_0_0j5
  · exact n9490_0_0j6
  · exact n9490_0_0j7
  · exact n9490_0_0j8
  · exact n9490_0_0j9
  · exact n9490_0_0j10
private theorem n9491_0_0j0 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t0
private theorem n9491_0_0j1 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t1
private theorem n9491_0_0j2 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t2
private theorem n9491_0_0j3 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t3
private theorem n9491_0_0j5 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t5
private theorem n9491_0_0j6 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9491_0_0v (fun _ => activeSpan135) n9491_0_0t6
private theorem n9491_0_0j7 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t7
private theorem n9491_0_0j8 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t8
private theorem n9491_0_0j9 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9491_0_0v (by simp) n9491_0_0t9
private theorem n9491_0_0j4 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9491_valid endpointValue9492_valid endpointPass9491_4
private theorem n9491_0_0j10 : SpanFeatureComponent (atomOwner ⟨9491,by decide⟩) 135 (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) (⟨711487,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9491_valid endpointValue9492_valid endpointPass9491_10
theorem atomReplay9491 : Numerics.SpanFeatureBounds (atomOwner ⟨9491,by decide⟩) (atomSpan ⟨9491,by decide⟩) (atomLeft ⟨9491,by decide⟩) (atomRight ⟨9491,by decide⟩) := by
  have hs : atomSpan ⟨9491,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9491,by decide⟩ = (⟨30735830701,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9491,by decide⟩ = (⟨711487,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9491_0_0j0
  · exact n9491_0_0j1
  · exact n9491_0_0j2
  · exact n9491_0_0j3
  · exact n9491_0_0j4
  · exact n9491_0_0j5
  · exact n9491_0_0j6
  · exact n9491_0_0j7
  · exact n9491_0_0j8
  · exact n9491_0_0j9
  · exact n9491_0_0j10
private theorem n9492_0_0j0 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t0
private theorem n9492_0_0j1 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t1
private theorem n9492_0_0j2 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t2
private theorem n9492_0_0j3 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t3
private theorem n9492_0_0j5 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t5
private theorem n9492_0_0j6 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9492_0_0v (fun _ => activeSpan135) n9492_0_0t6
private theorem n9492_0_0j7 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t7
private theorem n9492_0_0j8 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t8
private theorem n9492_0_0j9 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9492_0_0v (by simp) n9492_0_0t9
private theorem n9492_0_0j4 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9492_valid endpointValue9493_valid endpointPass9492_4
private theorem n9492_0_0j10 : SpanFeatureComponent (atomOwner ⟨9492,by decide⟩) 135 (⟨711487,1048576,by decide,by decide⟩ : ℚ) (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9492_valid endpointValue9493_valid endpointPass9492_10
theorem atomReplay9492 : Numerics.SpanFeatureBounds (atomOwner ⟨9492,by decide⟩) (atomSpan ⟨9492,by decide⟩) (atomLeft ⟨9492,by decide⟩) (atomRight ⟨9492,by decide⟩) := by
  have hs : atomSpan ⟨9492,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9492,by decide⟩ = (⟨711487,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9492,by decide⟩ = (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9492_0_0j0
  · exact n9492_0_0j1
  · exact n9492_0_0j2
  · exact n9492_0_0j3
  · exact n9492_0_0j4
  · exact n9492_0_0j5
  · exact n9492_0_0j6
  · exact n9492_0_0j7
  · exact n9492_0_0j8
  · exact n9492_0_0j9
  · exact n9492_0_0j10
private theorem n9493_0_0j0 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t0
private theorem n9493_0_0j1 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t1
private theorem n9493_0_0j2 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t2
private theorem n9493_0_0j3 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t3
private theorem n9493_0_0j5 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t5
private theorem n9493_0_0j6 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9493_0_0v (fun _ => activeSpan135) n9493_0_0t6
private theorem n9493_0_0j7 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t7
private theorem n9493_0_0j8 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t8
private theorem n9493_0_0j9 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9493_0_0v (by simp) n9493_0_0t9
private theorem n9493_0_0j4 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9493_valid endpointValue9494_valid endpointPass9493_4
private theorem n9493_0_0j10 : SpanFeatureComponent (atomOwner ⟨9493,by decide⟩) 135 (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9493_valid endpointValue9494_valid endpointPass9493_10
theorem atomReplay9493 : Numerics.SpanFeatureBounds (atomOwner ⟨9493,by decide⟩) (atomSpan ⟨9493,by decide⟩) (atomLeft ⟨9493,by decide⟩) (atomRight ⟨9493,by decide⟩) := by
  have hs : atomSpan ⟨9493,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9493,by decide⟩ = (⟨30736645451,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9493,by decide⟩ = (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9493_0_0j0
  · exact n9493_0_0j1
  · exact n9493_0_0j2
  · exact n9493_0_0j3
  · exact n9493_0_0j4
  · exact n9493_0_0j5
  · exact n9493_0_0j6
  · exact n9493_0_0j7
  · exact n9493_0_0j8
  · exact n9493_0_0j9
  · exact n9493_0_0j10
private theorem n9494_0_0j0 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t0
private theorem n9494_0_0j1 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t1
private theorem n9494_0_0j2 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t2
private theorem n9494_0_0j3 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t3
private theorem n9494_0_0j5 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t5
private theorem n9494_0_0j6 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9494_0_0v (fun _ => activeSpan135) n9494_0_0t6
private theorem n9494_0_0j7 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t7
private theorem n9494_0_0j8 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t8
private theorem n9494_0_0j9 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9494_0_0v (by simp) n9494_0_0t9
private theorem n9494_0_0j4 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9494_valid endpointValue9495_valid endpointPass9494_4
private theorem n9494_0_0j10 : SpanFeatureComponent (atomOwner ⟨9494,by decide⟩) 135 (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) (⟨227684871,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9494_valid endpointValue9495_valid endpointPass9494_10
theorem atomReplay9494 : Numerics.SpanFeatureBounds (atomOwner ⟨9494,by decide⟩) (atomSpan ⟨9494,by decide⟩) (atomLeft ⟨9494,by decide⟩) (atomRight ⟨9494,by decide⟩) := by
  have hs : atomSpan ⟨9494,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9494,by decide⟩ = (⟨3842131481,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9494,by decide⟩ = (⟨227684871,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9494_0_0j0
  · exact n9494_0_0j1
  · exact n9494_0_0j2
  · exact n9494_0_0j3
  · exact n9494_0_0j4
  · exact n9494_0_0j5
  · exact n9494_0_0j6
  · exact n9494_0_0j7
  · exact n9494_0_0j8
  · exact n9494_0_0j9
  · exact n9494_0_0j10
private theorem n9495_0_0j0 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t0
private theorem n9495_0_0j1 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t1
private theorem n9495_0_0j2 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t2
private theorem n9495_0_0j3 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t3
private theorem n9495_0_0j5 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t5
private theorem n9495_0_0j6 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9495_0_0v (fun _ => activeSpan135) n9495_0_0t6
private theorem n9495_0_0j7 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t7
private theorem n9495_0_0j8 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t8
private theorem n9495_0_0j9 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9495_0_0v (by simp) n9495_0_0t9
private theorem n9495_0_0j4 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9495_valid endpointValue9496_valid endpointPass9495_4
private theorem n9495_0_0j10 : SpanFeatureComponent (atomOwner ⟨9495,by decide⟩) 135 (⟨227684871,335544320,by decide,by decide⟩ : ℚ) (⟨7504361,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9495_valid endpointValue9496_valid endpointPass9495_10
theorem atomReplay9495 : Numerics.SpanFeatureBounds (atomOwner ⟨9495,by decide⟩) (atomSpan ⟨9495,by decide⟩) (atomLeft ⟨9495,by decide⟩) (atomRight ⟨9495,by decide⟩) := by
  have hs : atomSpan ⟨9495,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9495,by decide⟩ = (⟨227684871,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9495,by decide⟩ = (⟨7504361,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9495_0_0j0
  · exact n9495_0_0j1
  · exact n9495_0_0j2
  · exact n9495_0_0j3
  · exact n9495_0_0j4
  · exact n9495_0_0j5
  · exact n9495_0_0j6
  · exact n9495_0_0j7
  · exact n9495_0_0j8
  · exact n9495_0_0j9
  · exact n9495_0_0j10
private theorem n9496_0_0j0 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t0
private theorem n9496_0_0j1 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t1
private theorem n9496_0_0j2 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t2
private theorem n9496_0_0j3 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t3
private theorem n9496_0_0j5 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t5
private theorem n9496_0_0j6 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9496_0_0v (fun _ => activeSpan135) n9496_0_0t6
private theorem n9496_0_0j7 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t7
private theorem n9496_0_0j8 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t8
private theorem n9496_0_0j9 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9496_0_0v (by simp) n9496_0_0t9
private theorem n9496_0_0j4 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9496_valid endpointValue9497_valid endpointPass9496_4
private theorem n9496_0_0j10 : SpanFeatureComponent (atomOwner ⟨9496,by decide⟩) 135 (⟨7504361,11059200,by decide,by decide⟩ : ℚ) (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9496_valid endpointValue9497_valid endpointPass9496_10
theorem atomReplay9496 : Numerics.SpanFeatureBounds (atomOwner ⟨9496,by decide⟩) (atomSpan ⟨9496,by decide⟩) (atomLeft ⟨9496,by decide⟩) (atomRight ⟨9496,by decide⟩) := by
  have hs : atomSpan ⟨9496,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9496,by decide⟩ = (⟨7504361,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9496,by decide⟩ = (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9496_0_0j0
  · exact n9496_0_0j1
  · exact n9496_0_0j2
  · exact n9496_0_0j3
  · exact n9496_0_0j4
  · exact n9496_0_0j5
  · exact n9496_0_0j6
  · exact n9496_0_0j7
  · exact n9496_0_0j8
  · exact n9496_0_0j9
  · exact n9496_0_0j10
private theorem n9497_0_0j0 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t0
private theorem n9497_0_0j1 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t1
private theorem n9497_0_0j2 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t2
private theorem n9497_0_0j3 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t3
private theorem n9497_0_0j5 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t5
private theorem n9497_0_0j6 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9497_0_0v (fun _ => activeSpan135) n9497_0_0t6
private theorem n9497_0_0j7 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t7
private theorem n9497_0_0j8 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t8
private theorem n9497_0_0j9 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9497_0_0v (by simp) n9497_0_0t9
private theorem n9497_0_0j4 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9497_valid endpointValue9498_valid endpointPass9497_4
private theorem n9497_0_0j10 : SpanFeatureComponent (atomOwner ⟨9497,by decide⟩) 135 (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) (⟨142308661,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9497_valid endpointValue9498_valid endpointPass9497_10
theorem atomReplay9497 : Numerics.SpanFeatureBounds (atomOwner ⟨9497,by decide⟩) (atomSpan ⟨9497,by decide⟩) (atomLeft ⟨9497,by decide⟩) (atomRight ⟨9497,by decide⟩) := by
  have hs : atomSpan ⟨9497,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9497,by decide⟩ = (⟨6147653411,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9497,by decide⟩ = (⟨142308661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9497_0_0j0
  · exact n9497_0_0j1
  · exact n9497_0_0j2
  · exact n9497_0_0j3
  · exact n9497_0_0j4
  · exact n9497_0_0j5
  · exact n9497_0_0j6
  · exact n9497_0_0j7
  · exact n9497_0_0j8
  · exact n9497_0_0j9
  · exact n9497_0_0j10
private theorem n9498_0_0j0 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t0
private theorem n9498_0_0j1 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t1
private theorem n9498_0_0j2 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t2
private theorem n9498_0_0j3 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t3
private theorem n9498_0_0j5 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t5
private theorem n9498_0_0j6 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9498_0_0v (fun _ => activeSpan135) n9498_0_0t6
private theorem n9498_0_0j7 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t7
private theorem n9498_0_0j8 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t8
private theorem n9498_0_0j9 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9498_0_0v (by simp) n9498_0_0t9
private theorem n9498_0_0j4 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9498_valid endpointValue9499_valid endpointPass9498_4
private theorem n9498_0_0j10 : SpanFeatureComponent (atomOwner ⟨9498,by decide⟩) 135 (⟨142308661,209715200,by decide,by decide⟩ : ℚ) (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9498_valid endpointValue9499_valid endpointPass9498_10
theorem atomReplay9498 : Numerics.SpanFeatureBounds (atomOwner ⟨9498,by decide⟩) (atomSpan ⟨9498,by decide⟩) (atomLeft ⟨9498,by decide⟩) (atomRight ⟨9498,by decide⟩) := by
  have hs : atomSpan ⟨9498,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9498,by decide⟩ = (⟨142308661,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9498,by decide⟩ = (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9498_0_0j0
  · exact n9498_0_0j1
  · exact n9498_0_0j2
  · exact n9498_0_0j3
  · exact n9498_0_0j4
  · exact n9498_0_0j5
  · exact n9498_0_0j6
  · exact n9498_0_0j7
  · exact n9498_0_0j8
  · exact n9498_0_0j9
  · exact n9498_0_0j10
private theorem n9499_0_0j0 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t0
private theorem n9499_0_0j1 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t1
private theorem n9499_0_0j2 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t2
private theorem n9499_0_0j3 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t3
private theorem n9499_0_0j5 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t5
private theorem n9499_0_0j6 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9499_0_0v (fun _ => activeSpan135) n9499_0_0t6
private theorem n9499_0_0j7 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t7
private theorem n9499_0_0j8 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t8
private theorem n9499_0_0j9 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9499_0_0v (by simp) n9499_0_0t9
private theorem n9499_0_0j4 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9499_valid endpointValue9500_valid endpointPass9499_4
private theorem n9499_0_0j10 : SpanFeatureComponent (atomOwner ⟨9499,by decide⟩) 135 (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) (⟨96060863,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9499_valid endpointValue9500_valid endpointPass9499_10
theorem atomReplay9499 : Numerics.SpanFeatureBounds (atomOwner ⟨9499,by decide⟩) (atomSpan ⟨9499,by decide⟩) (atomLeft ⟨9499,by decide⟩) (atomRight ⟨9499,by decide⟩) := by
  have hs : atomSpan ⟨9499,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9499,by decide⟩ = (⟨30739073813,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9499,by decide⟩ = (⟨96060863,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9499_0_0j0
  · exact n9499_0_0j1
  · exact n9499_0_0j2
  · exact n9499_0_0j3
  · exact n9499_0_0j4
  · exact n9499_0_0j5
  · exact n9499_0_0j6
  · exact n9499_0_0j7
  · exact n9499_0_0j8
  · exact n9499_0_0j9
  · exact n9499_0_0j10
private theorem n9500_0_0j0 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t0
private theorem n9500_0_0j1 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t1
private theorem n9500_0_0j2 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t2
private theorem n9500_0_0j3 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t3
private theorem n9500_0_0j5 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t5
private theorem n9500_0_0j6 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9500_0_0v (fun _ => activeSpan135) n9500_0_0t6
private theorem n9500_0_0j7 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t7
private theorem n9500_0_0j8 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t8
private theorem n9500_0_0j9 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9500_0_0v (by simp) n9500_0_0t9
private theorem n9500_0_0j4 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9500_valid endpointValue9501_valid endpointPass9500_4
private theorem n9500_0_0j10 : SpanFeatureComponent (atomOwner ⟨9500,by decide⟩) 135 (⟨96060863,141557760,by decide,by decide⟩ : ℚ) (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9500_valid endpointValue9501_valid endpointPass9500_10
theorem atomReplay9500 : Numerics.SpanFeatureBounds (atomOwner ⟨9500,by decide⟩) (atomSpan ⟨9500,by decide⟩) (atomLeft ⟨9500,by decide⟩) (atomRight ⟨9500,by decide⟩) := by
  have hs : atomSpan ⟨9500,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9500,by decide⟩ = (⟨96060863,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9500,by decide⟩ = (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9500_0_0j0
  · exact n9500_0_0j1
  · exact n9500_0_0j2
  · exact n9500_0_0j3
  · exact n9500_0_0j4
  · exact n9500_0_0j5
  · exact n9500_0_0j6
  · exact n9500_0_0j7
  · exact n9500_0_0j8
  · exact n9500_0_0j9
  · exact n9500_0_0j10
private theorem n9501_0_0j0 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t0
private theorem n9501_0_0j1 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t1
private theorem n9501_0_0j2 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t2
private theorem n9501_0_0j3 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t3
private theorem n9501_0_0j5 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t5
private theorem n9501_0_0j6 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9501_0_0v (fun _ => activeSpan135) n9501_0_0t6
private theorem n9501_0_0j7 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t7
private theorem n9501_0_0j8 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t8
private theorem n9501_0_0j9 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9501_0_0v (by simp) n9501_0_0t9
private theorem n9501_0_0j4 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9501_valid endpointValue9502_valid endpointPass9501_4
private theorem n9501_0_0j10 : SpanFeatureComponent (atomOwner ⟨9501,by decide⟩) 135 (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9501_valid endpointValue9502_valid endpointPass9501_10
theorem atomReplay9501 : Numerics.SpanFeatureBounds (atomOwner ⟨9501,by decide⟩) (atomSpan ⟨9501,by decide⟩) (atomLeft ⟨9501,by decide⟩) (atomRight ⟨9501,by decide⟩) := by
  have hs : atomSpan ⟨9501,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9501,by decide⟩ = (⟨1138513993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9501,by decide⟩ = (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9501_0_0j0
  · exact n9501_0_0j1
  · exact n9501_0_0j2
  · exact n9501_0_0j3
  · exact n9501_0_0j4
  · exact n9501_0_0j5
  · exact n9501_0_0j6
  · exact n9501_0_0j7
  · exact n9501_0_0j8
  · exact n9501_0_0j9
  · exact n9501_0_0j10
private theorem n9502_0_0j0 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t0
private theorem n9502_0_0j1 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t1
private theorem n9502_0_0j2 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t2
private theorem n9502_0_0j3 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t3
private theorem n9502_0_0j5 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t5
private theorem n9502_0_0j6 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9502_0_0v (fun _ => activeSpan135) n9502_0_0t6
private theorem n9502_0_0j7 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t7
private theorem n9502_0_0j8 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t8
private theorem n9502_0_0j9 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9502_0_0v (by simp) n9502_0_0t9
private theorem n9502_0_0j4 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9502_valid endpointValue9503_valid endpointPass9502_4
private theorem n9502_0_0j10 : SpanFeatureComponent (atomOwner ⟨9502,by decide⟩) 135 (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9502_valid endpointValue9503_valid endpointPass9502_10
theorem atomReplay9502 : Numerics.SpanFeatureBounds (atomOwner ⟨9502,by decide⟩) (atomSpan ⟨9502,by decide⟩) (atomLeft ⟨9502,by decide⟩) (atomRight ⟨9502,by decide⟩) := by
  have hs : atomSpan ⟨9502,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9502,by decide⟩ = (⟨768506969,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9502,by decide⟩ = (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9502_0_0j0
  · exact n9502_0_0j1
  · exact n9502_0_0j2
  · exact n9502_0_0j3
  · exact n9502_0_0j4
  · exact n9502_0_0j5
  · exact n9502_0_0j6
  · exact n9502_0_0j7
  · exact n9502_0_0j8
  · exact n9502_0_0j9
  · exact n9502_0_0j10
private theorem n9503_0_0j0 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t0
private theorem n9503_0_0j1 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t1
private theorem n9503_0_0j2 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t2
private theorem n9503_0_0j3 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t3
private theorem n9503_0_0j5 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t5
private theorem n9503_0_0j6 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9503_0_0v (fun _ => activeSpan135) n9503_0_0t6
private theorem n9503_0_0j7 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t7
private theorem n9503_0_0j8 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t8
private theorem n9503_0_0j9 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9503_0_0v (by simp) n9503_0_0t9
private theorem n9503_0_0j4 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9503_valid endpointValue9504_valid endpointPass9503_4
private theorem n9503_0_0j10 : SpanFeatureComponent (atomOwner ⟨9503,by decide⟩) 135 (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) (⟨2223747,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9503_valid endpointValue9504_valid endpointPass9503_10
theorem atomReplay9503 : Numerics.SpanFeatureBounds (atomOwner ⟨9503,by decide⟩) (atomSpan ⟨9503,by decide⟩) (atomLeft ⟨9503,by decide⟩) (atomRight ⟨9503,by decide⟩) := by
  have hs : atomSpan ⟨9503,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9503,by decide⟩ = (⟨30740679001,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9503,by decide⟩ = (⟨2223747,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9503_0_0j0
  · exact n9503_0_0j1
  · exact n9503_0_0j2
  · exact n9503_0_0j3
  · exact n9503_0_0j4
  · exact n9503_0_0j5
  · exact n9503_0_0j6
  · exact n9503_0_0j7
  · exact n9503_0_0j8
  · exact n9503_0_0j9
  · exact n9503_0_0j10

theorem replayPart296 : CoversIndices AtomReplayed 9472 9504 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9472 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9472
  · intro h
    exact atomReplay9473
  · intro h
    exact atomReplay9474
  · intro h
    exact atomReplay9475
  · intro h
    exact atomReplay9476
  · intro h
    exact atomReplay9477
  · intro h
    exact atomReplay9478
  · intro h
    exact atomReplay9479
  · intro h
    exact atomReplay9480
  · intro h
    exact atomReplay9481
  · intro h
    exact atomReplay9482
  · intro h
    exact atomReplay9483
  · intro h
    exact atomReplay9484
  · intro h
    exact atomReplay9485
  · intro h
    exact atomReplay9486
  · intro h
    exact atomReplay9487
  · intro h
    exact atomReplay9488
  · intro h
    exact atomReplay9489
  · intro h
    exact atomReplay9490
  · intro h
    exact atomReplay9491
  · intro h
    exact atomReplay9492
  · intro h
    exact atomReplay9493
  · intro h
    exact atomReplay9494
  · intro h
    exact atomReplay9495
  · intro h
    exact atomReplay9496
  · intro h
    exact atomReplay9497
  · intro h
    exact atomReplay9498
  · intro h
    exact atomReplay9499
  · intro h
    exact atomReplay9500
  · intro h
    exact atomReplay9501
  · intro h
    exact atomReplay9502
  · intro h
    exact atomReplay9503
end Frankl.CertificateFeature
