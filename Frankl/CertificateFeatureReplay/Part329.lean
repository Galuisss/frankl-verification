import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part329
import Frankl.CertificateFeatureReplay.Part327
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10528_0_0j0 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t0
private theorem n10528_0_0j1 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t1
private theorem n10528_0_0j2 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t2
private theorem n10528_0_0j3 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t3
private theorem n10528_0_0j5 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t5
private theorem n10528_0_0j6 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10528_0_0v (fun _ => activeSpan137) n10528_0_0t6
private theorem n10528_0_0j7 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t7
private theorem n10528_0_0j8 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t8
private theorem n10528_0_0j9 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10528_0_0v (by simp) n10528_0_0t9
private theorem n10528_0_0j4 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10528_valid endpointValue10529_valid endpointPass10528_4
private theorem n10528_0_0j10 : SpanFeatureComponent (atomOwner ⟨10528,by decide⟩) 137 (⟨485827397,707788800,by decide,by decide⟩ : ℚ) (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10528_valid endpointValue10529_valid endpointPass10528_10
theorem atomReplay10528 : Numerics.SpanFeatureBounds (atomOwner ⟨10528,by decide⟩) (atomSpan ⟨10528,by decide⟩) (atomLeft ⟨10528,by decide⟩) (atomRight ⟨10528,by decide⟩) := by
  have hs : atomSpan ⟨10528,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10528,by decide⟩ = (⟨485827397,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10528,by decide⟩ = (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10528_0_0j0
  · exact n10528_0_0j1
  · exact n10528_0_0j2
  · exact n10528_0_0j3
  · exact n10528_0_0j4
  · exact n10528_0_0j5
  · exact n10528_0_0j6
  · exact n10528_0_0j7
  · exact n10528_0_0j8
  · exact n10528_0_0j9
  · exact n10528_0_0j10
private theorem n10529_0_0j0 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t0
private theorem n10529_0_0j1 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t1
private theorem n10529_0_0j2 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t2
private theorem n10529_0_0j3 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t3
private theorem n10529_0_0j5 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t5
private theorem n10529_0_0j6 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10529_0_0v (fun _ => activeSpan137) n10529_0_0t6
private theorem n10529_0_0j7 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t7
private theorem n10529_0_0j8 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t8
private theorem n10529_0_0j9 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10529_0_0v (by simp) n10529_0_0t9
private theorem n10529_0_0j4 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10529_valid endpointValue10530_valid endpointPass10529_4
private theorem n10529_0_0j10 : SpanFeatureComponent (atomOwner ⟨10529,by decide⟩) 137 (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) (⟨143952587,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10529_valid endpointValue10530_valid endpointPass10529_10
theorem atomReplay10529 : Numerics.SpanFeatureBounds (atomOwner ⟨10529,by decide⟩) (atomSpan ⟨10529,by decide⟩) (atomLeft ⟨10529,by decide⟩) (atomRight ⟨10529,by decide⟩) := by
  have hs : atomSpan ⟨10529,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10529,by decide⟩ = (⟨6218671151,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10529,by decide⟩ = (⟨143952587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10529_0_0j0
  · exact n10529_0_0j1
  · exact n10529_0_0j2
  · exact n10529_0_0j3
  · exact n10529_0_0j4
  · exact n10529_0_0j5
  · exact n10529_0_0j6
  · exact n10529_0_0j7
  · exact n10529_0_0j8
  · exact n10529_0_0j9
  · exact n10529_0_0j10
private theorem n10530_0_0j0 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t0
private theorem n10530_0_0j1 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t1
private theorem n10530_0_0j2 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t2
private theorem n10530_0_0j3 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t3
private theorem n10530_0_0j5 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t5
private theorem n10530_0_0j6 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10530_0_0v (fun _ => activeSpan137) n10530_0_0t6
private theorem n10530_0_0j7 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t7
private theorem n10530_0_0j8 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t8
private theorem n10530_0_0j9 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10530_0_0v (by simp) n10530_0_0t9
private theorem n10530_0_0j4 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10530_valid endpointValue10531_valid endpointPass10530_4
private theorem n10530_0_0j10 : SpanFeatureComponent (atomOwner ⟨10530,by decide⟩) 137 (⟨143952587,209715200,by decide,by decide⟩ : ℚ) (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10530_valid endpointValue10531_valid endpointPass10530_10
theorem atomReplay10530 : Numerics.SpanFeatureBounds (atomOwner ⟨10530,by decide⟩) (atomSpan ⟨10530,by decide⟩) (atomLeft ⟨10530,by decide⟩) (atomRight ⟨10530,by decide⟩) := by
  have hs : atomSpan ⟨10530,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10530,by decide⟩ = (⟨143952587,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10530,by decide⟩ = (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10530_0_0j0
  · exact n10530_0_0j1
  · exact n10530_0_0j2
  · exact n10530_0_0j3
  · exact n10530_0_0j4
  · exact n10530_0_0j5
  · exact n10530_0_0j6
  · exact n10530_0_0j7
  · exact n10530_0_0j8
  · exact n10530_0_0j9
  · exact n10530_0_0j10
private theorem n10531_0_0j0 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t0
private theorem n10531_0_0j1 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t1
private theorem n10531_0_0j2 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t2
private theorem n10531_0_0j3 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t3
private theorem n10531_0_0j5 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t5
private theorem n10531_0_0j6 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10531_0_0v (fun _ => activeSpan137) n10531_0_0t6
private theorem n10531_0_0j7 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t7
private theorem n10531_0_0j8 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t8
private theorem n10531_0_0j9 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10531_0_0v (by simp) n10531_0_0t9
private theorem n10531_0_0j4 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10531_valid endpointValue10532_valid endpointPass10531_4
private theorem n10531_0_0j10 : SpanFeatureComponent (atomOwner ⟨10531,by decide⟩) 137 (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) (⟨7591447,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10531_valid endpointValue10532_valid endpointPass10531_10
theorem atomReplay10531 : Numerics.SpanFeatureBounds (atomOwner ⟨10531,by decide⟩) (atomSpan ⟨10531,by decide⟩) (atomLeft ⟨10531,by decide⟩) (atomRight ⟨10531,by decide⟩) := by
  have hs : atomSpan ⟨10531,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10531,by decide⟩ = (⟨31094162513,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10531,by decide⟩ = (⟨7591447,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10531_0_0j0
  · exact n10531_0_0j1
  · exact n10531_0_0j2
  · exact n10531_0_0j3
  · exact n10531_0_0j4
  · exact n10531_0_0j5
  · exact n10531_0_0j6
  · exact n10531_0_0j7
  · exact n10531_0_0j8
  · exact n10531_0_0j9
  · exact n10531_0_0j10
private theorem n10532_0_0j0 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t0
private theorem n10532_0_0j1 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t1
private theorem n10532_0_0j2 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t2
private theorem n10532_0_0j3 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t3
private theorem n10532_0_0j5 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t5
private theorem n10532_0_0j6 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10532_0_0v (fun _ => activeSpan137) n10532_0_0t6
private theorem n10532_0_0j7 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t7
private theorem n10532_0_0j8 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t8
private theorem n10532_0_0j9 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10532_0_0v (by simp) n10532_0_0t9
private theorem n10532_0_0j4 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10532_valid endpointValue10533_valid endpointPass10532_4
private theorem n10532_0_0j10 : SpanFeatureComponent (atomOwner ⟨10532,by decide⟩) 137 (⟨7591447,11059200,by decide,by decide⟩ : ℚ) (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10532_valid endpointValue10533_valid endpointPass10532_10
theorem atomReplay10532 : Numerics.SpanFeatureBounds (atomOwner ⟨10532,by decide⟩) (atomSpan ⟨10532,by decide⟩) (atomLeft ⟨10532,by decide⟩) (atomRight ⟨10532,by decide⟩) := by
  have hs : atomSpan ⟨10532,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10532,by decide⟩ = (⟨7591447,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10532,by decide⟩ = (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10532_0_0j0
  · exact n10532_0_0j1
  · exact n10532_0_0j2
  · exact n10532_0_0j3
  · exact n10532_0_0j4
  · exact n10532_0_0j5
  · exact n10532_0_0j6
  · exact n10532_0_0j7
  · exact n10532_0_0j8
  · exact n10532_0_0j9
  · exact n10532_0_0j10
private theorem n10533_0_0j0 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t0
private theorem n10533_0_0j1 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t1
private theorem n10533_0_0j2 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t2
private theorem n10533_0_0j3 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t3
private theorem n10533_0_0j5 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t5
private theorem n10533_0_0j6 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10533_0_0v (fun _ => activeSpan137) n10533_0_0t6
private theorem n10533_0_0j7 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t7
private theorem n10533_0_0j8 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t8
private theorem n10533_0_0j9 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10533_0_0v (by simp) n10533_0_0t9
private theorem n10533_0_0j4 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10533_valid endpointValue10534_valid endpointPass10533_4
private theorem n10533_0_0j10 : SpanFeatureComponent (atomOwner ⟨10533,by decide⟩) 137 (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10533_valid endpointValue10534_valid endpointPass10533_10
theorem atomReplay10533 : Numerics.SpanFeatureBounds (atomOwner ⟨10533,by decide⟩) (atomSpan ⟨10533,by decide⟩) (atomLeft ⟨10533,by decide⟩) (atomRight ⟨10533,by decide⟩) := by
  have hs : atomSpan ⟨10533,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10533,by decide⟩ = (⟨1151665629,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10533,by decide⟩ = (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10533_0_0j0
  · exact n10533_0_0j1
  · exact n10533_0_0j2
  · exact n10533_0_0j3
  · exact n10533_0_0j4
  · exact n10533_0_0j5
  · exact n10533_0_0j6
  · exact n10533_0_0j7
  · exact n10533_0_0j8
  · exact n10533_0_0j9
  · exact n10533_0_0j10
private theorem n10534_0_0j0 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t0
private theorem n10534_0_0j1 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t1
private theorem n10534_0_0j2 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t2
private theorem n10534_0_0j3 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t3
private theorem n10534_0_0j5 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t5
private theorem n10534_0_0j6 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10534_0_0v (fun _ => activeSpan137) n10534_0_0t6
private theorem n10534_0_0j7 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t7
private theorem n10534_0_0j8 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t8
private theorem n10534_0_0j9 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10534_0_0v (by simp) n10534_0_0t9
private theorem n10534_0_0j4 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10534_valid endpointValue10535_valid endpointPass10534_4
private theorem n10534_0_0j10 : SpanFeatureComponent (atomOwner ⟨10534,by decide⟩) 137 (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10534_valid endpointValue10535_valid endpointPass10534_10
theorem atomReplay10534 : Numerics.SpanFeatureBounds (atomOwner ⟨10534,by decide⟩) (atomSpan ⟨10534,by decide⟩) (atomLeft ⟨10534,by decide⟩) (atomRight ⟨10534,by decide⟩) := by
  have hs : atomSpan ⟨10534,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10534,by decide⟩ = (⟨777384443,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10534,by decide⟩ = (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10534_0_0j0
  · exact n10534_0_0j1
  · exact n10534_0_0j2
  · exact n10534_0_0j3
  · exact n10534_0_0j4
  · exact n10534_0_0j5
  · exact n10534_0_0j6
  · exact n10534_0_0j7
  · exact n10534_0_0j8
  · exact n10534_0_0j9
  · exact n10534_0_0j10
private theorem n10535_0_0j0 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t0
private theorem n10535_0_0j1 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t1
private theorem n10535_0_0j2 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t2
private theorem n10535_0_0j3 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t3
private theorem n10535_0_0j5 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t5
private theorem n10535_0_0j6 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10535_0_0v (fun _ => activeSpan137) n10535_0_0t6
private theorem n10535_0_0j7 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t7
private theorem n10535_0_0j8 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t8
private theorem n10535_0_0j9 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10535_0_0v (by simp) n10535_0_0t9
private theorem n10535_0_0j4 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10535_valid endpointValue10536_valid endpointPass10535_4
private theorem n10535_0_0j10 : SpanFeatureComponent (atomOwner ⟨10535,by decide⟩) 137 (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) (⟨17995481,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10535_valid endpointValue10536_valid endpointPass10535_10
theorem atomReplay10535 : Numerics.SpanFeatureBounds (atomOwner ⟨10535,by decide⟩) (atomSpan ⟨10535,by decide⟩) (atomLeft ⟨10535,by decide⟩) (atomRight ⟨10535,by decide⟩) := by
  have hs : atomSpan ⟨10535,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10535,by decide⟩ = (⟨31095784117,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10535,by decide⟩ = (⟨17995481,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10535_0_0j0
  · exact n10535_0_0j1
  · exact n10535_0_0j2
  · exact n10535_0_0j3
  · exact n10535_0_0j4
  · exact n10535_0_0j5
  · exact n10535_0_0j6
  · exact n10535_0_0j7
  · exact n10535_0_0j8
  · exact n10535_0_0j9
  · exact n10535_0_0j10
private theorem n10536_0_0j0 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t0
private theorem n10536_0_0j1 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t1
private theorem n10536_0_0j2 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t2
private theorem n10536_0_0j3 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t3
private theorem n10536_0_0j5 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t5
private theorem n10536_0_0j6 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10536_0_0v (fun _ => activeSpan137) n10536_0_0t6
private theorem n10536_0_0j7 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t7
private theorem n10536_0_0j8 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t8
private theorem n10536_0_0j9 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10536_0_0v (by simp) n10536_0_0t9
private theorem n10536_0_0j4 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10536_valid endpointValue10537_valid endpointPass10536_4
private theorem n10536_0_0j10 : SpanFeatureComponent (atomOwner ⟨10536,by decide⟩) 137 (⟨17995481,26214400,by decide,by decide⟩ : ℚ) (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10536_valid endpointValue10537_valid endpointPass10536_10
theorem atomReplay10536 : Numerics.SpanFeatureBounds (atomOwner ⟨10536,by decide⟩) (atomSpan ⟨10536,by decide⟩) (atomLeft ⟨10536,by decide⟩) (atomRight ⟨10536,by decide⟩) := by
  have hs : atomSpan ⟨10536,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10536,by decide⟩ = (⟨17995481,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10536,by decide⟩ = (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10536_0_0j0
  · exact n10536_0_0j1
  · exact n10536_0_0j2
  · exact n10536_0_0j3
  · exact n10536_0_0j4
  · exact n10536_0_0j5
  · exact n10536_0_0j6
  · exact n10536_0_0j7
  · exact n10536_0_0j8
  · exact n10536_0_0j9
  · exact n10536_0_0j10
private theorem n10537_0_0j0 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t0
private theorem n10537_0_0j1 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t1
private theorem n10537_0_0j2 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t2
private theorem n10537_0_0j3 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t3
private theorem n10537_0_0j5 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t5
private theorem n10537_0_0j6 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10537_0_0v (fun _ => activeSpan137) n10537_0_0t6
private theorem n10537_0_0j7 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t7
private theorem n10537_0_0j8 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t8
private theorem n10537_0_0j9 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10537_0_0v (by simp) n10537_0_0t9
private theorem n10537_0_0j4 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10537_valid endpointValue10538_valid endpointPass10537_4
private theorem n10537_0_0j10 : SpanFeatureComponent (atomOwner ⟨10537,by decide⟩) 137 (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10537_valid endpointValue10538_valid endpointPass10537_10
theorem atomReplay10537 : Numerics.SpanFeatureBounds (atomOwner ⟨10537,by decide⟩) (atomSpan ⟨10537,by decide⟩) (atomLeft ⟨10537,by decide⟩) (atomRight ⟨10537,by decide⟩) := by
  have hs : atomSpan ⟨10537,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10537,by decide⟩ = (⟨31096598867,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10537,by decide⟩ = (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10537_0_0j0
  · exact n10537_0_0j1
  · exact n10537_0_0j2
  · exact n10537_0_0j3
  · exact n10537_0_0j4
  · exact n10537_0_0j5
  · exact n10537_0_0j6
  · exact n10537_0_0j7
  · exact n10537_0_0j8
  · exact n10537_0_0j9
  · exact n10537_0_0j10
private theorem n10538_0_0j0 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t0
private theorem n10538_0_0j1 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t1
private theorem n10538_0_0j2 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t2
private theorem n10538_0_0j3 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t3
private theorem n10538_0_0j5 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t5
private theorem n10538_0_0j6 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10538_0_0v (fun _ => activeSpan137) n10538_0_0t6
private theorem n10538_0_0j7 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t7
private theorem n10538_0_0j8 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t8
private theorem n10538_0_0j9 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10538_0_0v (by simp) n10538_0_0t9
private theorem n10538_0_0j4 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10538_valid endpointValue10539_valid endpointPass10538_4
private theorem n10538_0_0j10 : SpanFeatureComponent (atomOwner ⟨10538,by decide⟩) 137 (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) (⟨230351231,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10538_valid endpointValue10539_valid endpointPass10538_10
theorem atomReplay10538 : Numerics.SpanFeatureBounds (atomOwner ⟨10538,by decide⟩) (atomSpan ⟨10538,by decide⟩) (atomLeft ⟨10538,by decide⟩) (atomRight ⟨10538,by decide⟩) := by
  have hs : atomSpan ⟨10538,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10538,by decide⟩ = (⟨3887125901,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10538,by decide⟩ = (⟨230351231,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10538_0_0j0
  · exact n10538_0_0j1
  · exact n10538_0_0j2
  · exact n10538_0_0j3
  · exact n10538_0_0j4
  · exact n10538_0_0j5
  · exact n10538_0_0j6
  · exact n10538_0_0j7
  · exact n10538_0_0j8
  · exact n10538_0_0j9
  · exact n10538_0_0j10
private theorem n10539_0_0j0 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t0
private theorem n10539_0_0j1 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t1
private theorem n10539_0_0j2 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t2
private theorem n10539_0_0j3 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t3
private theorem n10539_0_0j5 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t5
private theorem n10539_0_0j6 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10539_0_0v (fun _ => activeSpan137) n10539_0_0t6
private theorem n10539_0_0j7 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t7
private theorem n10539_0_0j8 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t8
private theorem n10539_0_0j9 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10539_0_0v (by simp) n10539_0_0t9
private theorem n10539_0_0j4 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10539_valid endpointValue10540_valid endpointPass10539_4
private theorem n10539_0_0j10 : SpanFeatureComponent (atomOwner ⟨10539,by decide⟩) 137 (⟨230351231,335544320,by decide,by decide⟩ : ℚ) (⟨60737941,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10539_valid endpointValue10540_valid endpointPass10539_10
theorem atomReplay10539 : Numerics.SpanFeatureBounds (atomOwner ⟨10539,by decide⟩) (atomSpan ⟨10539,by decide⟩) (atomLeft ⟨10539,by decide⟩) (atomRight ⟨10539,by decide⟩) := by
  have hs : atomSpan ⟨10539,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10539,by decide⟩ = (⟨230351231,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10539,by decide⟩ = (⟨60737941,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10539_0_0j0
  · exact n10539_0_0j1
  · exact n10539_0_0j2
  · exact n10539_0_0j3
  · exact n10539_0_0j4
  · exact n10539_0_0j5
  · exact n10539_0_0j6
  · exact n10539_0_0j7
  · exact n10539_0_0j8
  · exact n10539_0_0j9
  · exact n10539_0_0j10
private theorem n10540_0_0j0 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t0
private theorem n10540_0_0j1 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t1
private theorem n10540_0_0j2 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t2
private theorem n10540_0_0j3 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t3
private theorem n10540_0_0j5 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t5
private theorem n10540_0_0j6 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10540_0_0v (fun _ => activeSpan137) n10540_0_0t6
private theorem n10540_0_0j7 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t7
private theorem n10540_0_0j8 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t8
private theorem n10540_0_0j9 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10540_0_0v (by simp) n10540_0_0t9
private theorem n10540_0_0j4 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10540_valid endpointValue10541_valid endpointPass10540_4
private theorem n10540_0_0j10 : SpanFeatureComponent (atomOwner ⟨10540,by decide⟩) 137 (⟨60737941,88473600,by decide,by decide⟩ : ℚ) (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10540_valid endpointValue10541_valid endpointPass10540_10
theorem atomReplay10540 : Numerics.SpanFeatureBounds (atomOwner ⟨10540,by decide⟩) (atomSpan ⟨10540,by decide⟩) (atomLeft ⟨10540,by decide⟩) (atomRight ⟨10540,by decide⟩) := by
  have hs : atomSpan ⟨10540,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10540,by decide⟩ = (⟨60737941,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10540,by decide⟩ = (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10540_0_0j0
  · exact n10540_0_0j1
  · exact n10540_0_0j2
  · exact n10540_0_0j3
  · exact n10540_0_0j4
  · exact n10540_0_0j5
  · exact n10540_0_0j6
  · exact n10540_0_0j7
  · exact n10540_0_0j8
  · exact n10540_0_0j9
  · exact n10540_0_0j10
private theorem n10541_0_0j0 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t0
private theorem n10541_0_0j1 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t1
private theorem n10541_0_0j2 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t2
private theorem n10541_0_0j3 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t3
private theorem n10541_0_0j5 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t5
private theorem n10541_0_0j6 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10541_0_0v (fun _ => activeSpan137) n10541_0_0t6
private theorem n10541_0_0j7 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t7
private theorem n10541_0_0j8 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t8
private theorem n10541_0_0j9 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10541_0_0v (by simp) n10541_0_0t9
private theorem n10541_0_0j4 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10541_valid endpointValue10542_valid endpointPass10541_4
private theorem n10541_0_0j10 : SpanFeatureComponent (atomOwner ⟨10541,by decide⟩) 137 (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) (⟨143975217,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10541_valid endpointValue10542_valid endpointPass10541_10
theorem atomReplay10541 : Numerics.SpanFeatureBounds (atomOwner ⟨10541,by decide⟩) (atomSpan ⟨10541,by decide⟩) (atomLeft ⟨10541,by decide⟩) (atomRight ⟨10541,by decide⟩) := by
  have hs : atomSpan ⟨10541,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10541,by decide⟩ = (⟨31098236023,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10541,by decide⟩ = (⟨143975217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10541_0_0j0
  · exact n10541_0_0j1
  · exact n10541_0_0j2
  · exact n10541_0_0j3
  · exact n10541_0_0j4
  · exact n10541_0_0j5
  · exact n10541_0_0j6
  · exact n10541_0_0j7
  · exact n10541_0_0j8
  · exact n10541_0_0j9
  · exact n10541_0_0j10
private theorem n10542_0_0j0 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t0
private theorem n10542_0_0j1 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t1
private theorem n10542_0_0j2 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t2
private theorem n10542_0_0j3 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t3
private theorem n10542_0_0j5 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t5
private theorem n10542_0_0j6 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10542_0_0v (fun _ => activeSpan137) n10542_0_0t6
private theorem n10542_0_0j7 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t7
private theorem n10542_0_0j8 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t8
private theorem n10542_0_0j9 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10542_0_0v (by simp) n10542_0_0t9
private theorem n10542_0_0j4 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10542_valid endpointValue10543_valid endpointPass10542_4
private theorem n10542_0_0j10 : SpanFeatureComponent (atomOwner ⟨10542,by decide⟩) 137 (⟨143975217,209715200,by decide,by decide⟩ : ℚ) (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10542_valid endpointValue10543_valid endpointPass10542_10
theorem atomReplay10542 : Numerics.SpanFeatureBounds (atomOwner ⟨10542,by decide⟩) (atomSpan ⟨10542,by decide⟩) (atomLeft ⟨10542,by decide⟩) (atomRight ⟨10542,by decide⟩) := by
  have hs : atomSpan ⟨10542,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10542,by decide⟩ = (⟨143975217,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10542,by decide⟩ = (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10542_0_0j0
  · exact n10542_0_0j1
  · exact n10542_0_0j2
  · exact n10542_0_0j3
  · exact n10542_0_0j4
  · exact n10542_0_0j5
  · exact n10542_0_0j6
  · exact n10542_0_0j7
  · exact n10542_0_0j8
  · exact n10542_0_0j9
  · exact n10542_0_0j10
private theorem n10543_0_0j0 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t0
private theorem n10543_0_0j1 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t1
private theorem n10543_0_0j2 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t2
private theorem n10543_0_0j3 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t3
private theorem n10543_0_0j5 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t5
private theorem n10543_0_0j6 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10543_0_0v (fun _ => activeSpan137) n10543_0_0t6
private theorem n10543_0_0j7 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t7
private theorem n10543_0_0j8 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t8
private theorem n10543_0_0j9 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10543_0_0v (by simp) n10543_0_0t9
private theorem n10543_0_0j4 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10543_valid endpointValue10544_valid endpointPass10543_4
private theorem n10543_0_0j10 : SpanFeatureComponent (atomOwner ⟨10543,by decide⟩) 137 (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) (⟨19437169,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10543_valid endpointValue10544_valid endpointPass10543_10
theorem atomReplay10543 : Numerics.SpanFeatureBounds (atomOwner ⟨10543,by decide⟩) (atomSpan ⟨10543,by decide⟩) (atomLeft ⟨10543,by decide⟩) (atomRight ⟨10543,by decide⟩) := by
  have hs : atomSpan ⟨10543,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10543,by decide⟩ = (⟨31099058333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10543,by decide⟩ = (⟨19437169,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10543_0_0j0
  · exact n10543_0_0j1
  · exact n10543_0_0j2
  · exact n10543_0_0j3
  · exact n10543_0_0j4
  · exact n10543_0_0j5
  · exact n10543_0_0j6
  · exact n10543_0_0j7
  · exact n10543_0_0j8
  · exact n10543_0_0j9
  · exact n10543_0_0j10
private theorem n10544_0_0j0 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t0
private theorem n10544_0_0j1 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t1
private theorem n10544_0_0j2 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t2
private theorem n10544_0_0j3 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t3
private theorem n10544_0_0j5 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t5
private theorem n10544_0_0j6 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10544_0_0v (fun _ => activeSpan137) n10544_0_0t6
private theorem n10544_0_0j7 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t7
private theorem n10544_0_0j8 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t8
private theorem n10544_0_0j9 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10544_0_0v (by simp) n10544_0_0t9
private theorem n10544_0_0j4 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10544_valid endpointValue10545_valid endpointPass10544_4
private theorem n10544_0_0j10 : SpanFeatureComponent (atomOwner ⟨10544,by decide⟩) 137 (⟨19437169,28311552,by decide,by decide⟩ : ℚ) (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10544_valid endpointValue10545_valid endpointPass10544_10
theorem atomReplay10544 : Numerics.SpanFeatureBounds (atomOwner ⟨10544,by decide⟩) (atomSpan ⟨10544,by decide⟩) (atomLeft ⟨10544,by decide⟩) (atomRight ⟨10544,by decide⟩) := by
  have hs : atomSpan ⟨10544,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10544,by decide⟩ = (⟨19437169,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10544,by decide⟩ = (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10544_0_0j0
  · exact n10544_0_0j1
  · exact n10544_0_0j2
  · exact n10544_0_0j3
  · exact n10544_0_0j4
  · exact n10544_0_0j5
  · exact n10544_0_0j6
  · exact n10544_0_0j7
  · exact n10544_0_0j8
  · exact n10544_0_0j9
  · exact n10544_0_0j10
private theorem n10545_0_0j0 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t0
private theorem n10545_0_0j1 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t1
private theorem n10545_0_0j2 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t2
private theorem n10545_0_0j3 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t3
private theorem n10545_0_0j5 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t5
private theorem n10545_0_0j6 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10545_0_0v (fun _ => activeSpan137) n10545_0_0t6
private theorem n10545_0_0j7 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t7
private theorem n10545_0_0j8 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t8
private theorem n10545_0_0j9 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10545_0_0v (by simp) n10545_0_0t9
private theorem n10545_0_0j4 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10545_valid endpointValue10546_valid endpointPass10545_4
private theorem n10545_0_0j10 : SpanFeatureComponent (atomOwner ⟨10545,by decide⟩) 137 (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10545_valid endpointValue10546_valid endpointPass10545_10
theorem atomReplay10545 : Numerics.SpanFeatureBounds (atomOwner ⟨10545,by decide⟩) (atomSpan ⟨10545,by decide⟩) (atomLeft ⟨10545,by decide⟩) (atomRight ⟨10545,by decide⟩) := by
  have hs : atomSpan ⟨10545,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10545,by decide⟩ = (⟨1151847521,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10545,by decide⟩ = (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10545_0_0j0
  · exact n10545_0_0j1
  · exact n10545_0_0j2
  · exact n10545_0_0j3
  · exact n10545_0_0j4
  · exact n10545_0_0j5
  · exact n10545_0_0j6
  · exact n10545_0_0j7
  · exact n10545_0_0j8
  · exact n10545_0_0j9
  · exact n10545_0_0j10
private theorem n10546_0_0j0 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t0
private theorem n10546_0_0j1 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t1
private theorem n10546_0_0j2 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t2
private theorem n10546_0_0j3 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t3
private theorem n10546_0_0j5 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t5
private theorem n10546_0_0j6 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10546_0_0v (fun _ => activeSpan137) n10546_0_0t6
private theorem n10546_0_0j7 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t7
private theorem n10546_0_0j8 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t8
private theorem n10546_0_0j9 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10546_0_0v (by simp) n10546_0_0t9
private theorem n10546_0_0j4 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10546_valid endpointValue10547_valid endpointPass10546_4
private theorem n10546_0_0j10 : SpanFeatureComponent (atomOwner ⟨10546,by decide⟩) 137 (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10546_valid endpointValue10547_valid endpointPass10546_10
theorem atomReplay10546 : Numerics.SpanFeatureBounds (atomOwner ⟨10546,by decide⟩) (atomSpan ⟨10546,by decide⟩) (atomLeft ⟨10546,by decide⟩) (atomRight ⟨10546,by decide⟩) := by
  have hs : atomSpan ⟨10546,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10546,by decide⟩ = (⟨3887537041,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10546,by decide⟩ = (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10546_0_0j0
  · exact n10546_0_0j1
  · exact n10546_0_0j2
  · exact n10546_0_0j3
  · exact n10546_0_0j4
  · exact n10546_0_0j5
  · exact n10546_0_0j6
  · exact n10546_0_0j7
  · exact n10546_0_0j8
  · exact n10546_0_0j9
  · exact n10546_0_0j10
private theorem n10547_0_0j0 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t0
private theorem n10547_0_0j1 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t1
private theorem n10547_0_0j2 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t2
private theorem n10547_0_0j3 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t3
private theorem n10547_0_0j5 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t5
private theorem n10547_0_0j6 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10547_0_0v (fun _ => activeSpan137) n10547_0_0t6
private theorem n10547_0_0j7 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t7
private theorem n10547_0_0j8 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t8
private theorem n10547_0_0j9 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10547_0_0v (by simp) n10547_0_0t9
private theorem n10547_0_0j4 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10547_valid endpointValue10548_valid endpointPass10547_4
private theorem n10547_0_0j10 : SpanFeatureComponent (atomOwner ⟨10547,by decide⟩) 137 (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) (⟨35153,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10547_valid endpointValue10548_valid endpointPass10547_10
theorem atomReplay10547 : Numerics.SpanFeatureBounds (atomOwner ⟨10547,by decide⟩) (atomSpan ⟨10547,by decide⟩) (atomLeft ⟨10547,by decide⟩) (atomRight ⟨10547,by decide⟩) := by
  have hs : atomSpan ⟨10547,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10547,by decide⟩ = (⟨31100710177,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10547,by decide⟩ = (⟨35153,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10547_0_0j0
  · exact n10547_0_0j1
  · exact n10547_0_0j2
  · exact n10547_0_0j3
  · exact n10547_0_0j4
  · exact n10547_0_0j5
  · exact n10547_0_0j6
  · exact n10547_0_0j7
  · exact n10547_0_0j8
  · exact n10547_0_0j9
  · exact n10547_0_0j10
private theorem n10548_0_0j0 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t0
private theorem n10548_0_0j1 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t1
private theorem n10548_0_0j2 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t2
private theorem n10548_0_0j3 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t3
private theorem n10548_0_0j5 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t5
private theorem n10548_0_0j6 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10548_0_0v (fun _ => activeSpan137) n10548_0_0t6
private theorem n10548_0_0j7 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t7
private theorem n10548_0_0j8 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t8
private theorem n10548_0_0j9 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10548_0_0v (by simp) n10548_0_0t9
private theorem n10548_0_0j4 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10548_valid endpointValue10549_valid endpointPass10548_4
private theorem n10548_0_0j10 : SpanFeatureComponent (atomOwner ⟨10548,by decide⟩) 137 (⟨35153,51200,by decide,by decide⟩ : ℚ) (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10548_valid endpointValue10549_valid endpointPass10548_10
theorem atomReplay10548 : Numerics.SpanFeatureBounds (atomOwner ⟨10548,by decide⟩) (atomSpan ⟨10548,by decide⟩) (atomLeft ⟨10548,by decide⟩) (atomRight ⟨10548,by decide⟩) := by
  have hs : atomSpan ⟨10548,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10548,by decide⟩ = (⟨35153,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10548,by decide⟩ = (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10548_0_0j0
  · exact n10548_0_0j1
  · exact n10548_0_0j2
  · exact n10548_0_0j3
  · exact n10548_0_0j4
  · exact n10548_0_0j5
  · exact n10548_0_0j6
  · exact n10548_0_0j7
  · exact n10548_0_0j8
  · exact n10548_0_0j9
  · exact n10548_0_0j10
private theorem n10549_0_0j0 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t0
private theorem n10549_0_0j1 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t1
private theorem n10549_0_0j2 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t2
private theorem n10549_0_0j3 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t3
private theorem n10549_0_0j5 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t5
private theorem n10549_0_0j6 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10549_0_0v (fun _ => activeSpan137) n10549_0_0t6
private theorem n10549_0_0j7 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t7
private theorem n10549_0_0j8 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t8
private theorem n10549_0_0j9 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10549_0_0v (by simp) n10549_0_0t9
private theorem n10549_0_0j4 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10549_valid endpointValue10550_valid endpointPass10549_4
private theorem n10549_0_0j10 : SpanFeatureComponent (atomOwner ⟨10549,by decide⟩) 137 (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10549_valid endpointValue10550_valid endpointPass10549_10
theorem atomReplay10549 : Numerics.SpanFeatureBounds (atomOwner ⟨10549,by decide⟩) (atomSpan ⟨10549,by decide⟩) (atomLeft ⟨10549,by decide⟩) (atomRight ⟨10549,by decide⟩) := by
  have hs : atomSpan ⟨10549,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10549,by decide⟩ = (⟨6220307923,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10549,by decide⟩ = (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10549_0_0j0
  · exact n10549_0_0j1
  · exact n10549_0_0j2
  · exact n10549_0_0j3
  · exact n10549_0_0j4
  · exact n10549_0_0j5
  · exact n10549_0_0j6
  · exact n10549_0_0j7
  · exact n10549_0_0j8
  · exact n10549_0_0j9
  · exact n10549_0_0j10
private theorem n10550_0_0j0 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t0
private theorem n10550_0_0j1 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t1
private theorem n10550_0_0j2 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t2
private theorem n10550_0_0j3 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t3
private theorem n10550_0_0j5 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t5
private theorem n10550_0_0j6 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10550_0_0v (fun _ => activeSpan137) n10550_0_0t6
private theorem n10550_0_0j7 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t7
private theorem n10550_0_0j8 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t8
private theorem n10550_0_0j9 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10550_0_0v (by simp) n10550_0_0t9
private theorem n10550_0_0j4 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10550_valid endpointValue10551_valid endpointPass10550_4
private theorem n10550_0_0j10 : SpanFeatureComponent (atomOwner ⟨10550,by decide⟩) 137 (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10550_valid endpointValue10551_valid endpointPass10550_10
theorem atomReplay10550 : Numerics.SpanFeatureBounds (atomOwner ⟨10550,by decide⟩) (atomSpan ⟨10550,by decide⟩) (atomLeft ⟨10550,by decide⟩) (atomRight ⟨10550,by decide⟩) := by
  have hs : atomSpan ⟨10550,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10550,by decide⟩ = (⟨3887744399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10550,by decide⟩ = (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10550_0_0j0
  · exact n10550_0_0j1
  · exact n10550_0_0j2
  · exact n10550_0_0j3
  · exact n10550_0_0j4
  · exact n10550_0_0j5
  · exact n10550_0_0j6
  · exact n10550_0_0j7
  · exact n10550_0_0j8
  · exact n10550_0_0j9
  · exact n10550_0_0j10
private theorem n10551_0_0j0 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t0
private theorem n10551_0_0j1 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t1
private theorem n10551_0_0j2 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t2
private theorem n10551_0_0j3 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t3
private theorem n10551_0_0j5 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t5
private theorem n10551_0_0j6 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10551_0_0v (fun _ => activeSpan137) n10551_0_0t6
private theorem n10551_0_0j7 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t7
private theorem n10551_0_0j8 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t8
private theorem n10551_0_0j9 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10551_0_0v (by simp) n10551_0_0t9
private theorem n10551_0_0j4 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10551_valid endpointValue10552_valid endpointPass10551_4
private theorem n10551_0_0j10 : SpanFeatureComponent (atomOwner ⟨10551,by decide⟩) 137 (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) (⟨485981063,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10551_valid endpointValue10552_valid endpointPass10551_10
theorem atomReplay10551 : Numerics.SpanFeatureBounds (atomOwner ⟨10551,by decide⟩) (atomSpan ⟨10551,by decide⟩) (atomLeft ⟨10551,by decide⟩) (atomRight ⟨10551,by decide⟩) := by
  have hs : atomSpan ⟨10551,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10551,by decide⟩ = (⟨1151939679,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10551,by decide⟩ = (⟨485981063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10551_0_0j0
  · exact n10551_0_0j1
  · exact n10551_0_0j2
  · exact n10551_0_0j3
  · exact n10551_0_0j4
  · exact n10551_0_0j5
  · exact n10551_0_0j6
  · exact n10551_0_0j7
  · exact n10551_0_0j8
  · exact n10551_0_0j9
  · exact n10551_0_0j10
private theorem n10552_0_0j0 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t0
private theorem n10552_0_0j1 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t1
private theorem n10552_0_0j2 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t2
private theorem n10552_0_0j3 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t3
private theorem n10552_0_0j5 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t5
private theorem n10552_0_0j6 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10552_0_0v (fun _ => activeSpan137) n10552_0_0t6
private theorem n10552_0_0j7 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t7
private theorem n10552_0_0j8 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t8
private theorem n10552_0_0j9 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10552_0_0v (by simp) n10552_0_0t9
private theorem n10552_0_0j4 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10552_valid endpointValue10553_valid endpointPass10552_4
private theorem n10552_0_0j10 : SpanFeatureComponent (atomOwner ⟨10552,by decide⟩) 137 (⟨485981063,707788800,by decide,by decide⟩ : ℚ) (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10552_valid endpointValue10553_valid endpointPass10552_10
theorem atomReplay10552 : Numerics.SpanFeatureBounds (atomOwner ⟨10552,by decide⟩) (atomSpan ⟨10552,by decide⟩) (atomLeft ⟨10552,by decide⟩) (atomRight ⟨10552,by decide⟩) := by
  have hs : atomSpan ⟨10552,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10552,by decide⟩ = (⟨485981063,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10552,by decide⟩ = (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10552_0_0j0
  · exact n10552_0_0j1
  · exact n10552_0_0j2
  · exact n10552_0_0j3
  · exact n10552_0_0j4
  · exact n10552_0_0j5
  · exact n10552_0_0j6
  · exact n10552_0_0j7
  · exact n10552_0_0j8
  · exact n10552_0_0j9
  · exact n10552_0_0j10
private theorem n10553_0_0j0 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t0
private theorem n10553_0_0j1 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t1
private theorem n10553_0_0j2 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t2
private theorem n10553_0_0j3 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t3
private theorem n10553_0_0j5 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t5
private theorem n10553_0_0j6 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10553_0_0v (fun _ => activeSpan137) n10553_0_0t6
private theorem n10553_0_0j7 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t7
private theorem n10553_0_0j8 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t8
private theorem n10553_0_0j9 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10553_0_0v (by simp) n10553_0_0t9
private theorem n10553_0_0j4 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10553_valid endpointValue10554_valid endpointPass10553_4
private theorem n10553_0_0j10 : SpanFeatureComponent (atomOwner ⟨10553,by decide⟩) 137 (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) (⟨28799651,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10553_valid endpointValue10554_valid endpointPass10553_10
theorem atomReplay10553 : Numerics.SpanFeatureBounds (atomOwner ⟨10553,by decide⟩) (atomSpan ⟨10553,by decide⟩) (atomLeft ⟨10553,by decide⟩) (atomRight ⟨10553,by decide⟩) := by
  have hs : atomSpan ⟨10553,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10553,by decide⟩ = (⟨31103205283,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10553,by decide⟩ = (⟨28799651,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10553_0_0j0
  · exact n10553_0_0j1
  · exact n10553_0_0j2
  · exact n10553_0_0j3
  · exact n10553_0_0j4
  · exact n10553_0_0j5
  · exact n10553_0_0j6
  · exact n10553_0_0j7
  · exact n10553_0_0j8
  · exact n10553_0_0j9
  · exact n10553_0_0j10
private theorem n10554_0_0j0 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t0
private theorem n10554_0_0j1 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t1
private theorem n10554_0_0j2 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t2
private theorem n10554_0_0j3 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t3
private theorem n10554_0_0j5 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t5
private theorem n10554_0_0j6 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10554_0_0v (fun _ => activeSpan137) n10554_0_0t6
private theorem n10554_0_0j7 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t7
private theorem n10554_0_0j8 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t8
private theorem n10554_0_0j9 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10554_0_0v (by simp) n10554_0_0t9
private theorem n10554_0_0j4 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10554_valid endpointValue10555_valid endpointPass10554_4
private theorem n10554_0_0j10 : SpanFeatureComponent (atomOwner ⟨10554,by decide⟩) 137 (⟨28799651,41943040,by decide,by decide⟩ : ℚ) (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10554_valid endpointValue10555_valid endpointPass10554_10
theorem atomReplay10554 : Numerics.SpanFeatureBounds (atomOwner ⟨10554,by decide⟩) (atomSpan ⟨10554,by decide⟩) (atomLeft ⟨10554,by decide⟩) (atomRight ⟨10554,by decide⟩) := by
  have hs : atomSpan ⟨10554,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10554,by decide⟩ = (⟨28799651,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10554,by decide⟩ = (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10554_0_0j0
  · exact n10554_0_0j1
  · exact n10554_0_0j2
  · exact n10554_0_0j3
  · exact n10554_0_0j4
  · exact n10554_0_0j5
  · exact n10554_0_0j6
  · exact n10554_0_0j7
  · exact n10554_0_0j8
  · exact n10554_0_0j9
  · exact n10554_0_0j10
private theorem n10555_0_0j0 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t0
private theorem n10555_0_0j1 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t1
private theorem n10555_0_0j2 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t2
private theorem n10555_0_0j3 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t3
private theorem n10555_0_0j5 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t5
private theorem n10555_0_0j6 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10555_0_0v (fun _ => activeSpan137) n10555_0_0t6
private theorem n10555_0_0j7 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t7
private theorem n10555_0_0j8 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t8
private theorem n10555_0_0j9 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10555_0_0v (by simp) n10555_0_0t9
private theorem n10555_0_0j4 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10555_valid endpointValue10556_valid endpointPass10555_4
private theorem n10555_0_0j10 : SpanFeatureComponent (atomOwner ⟨10555,by decide⟩) 137 (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) (⟨60750899,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10555_valid endpointValue10556_valid endpointPass10555_10
theorem atomReplay10555 : Numerics.SpanFeatureBounds (atomOwner ⟨10555,by decide⟩) (atomSpan ⟨10555,by decide⟩) (atomLeft ⟨10555,by decide⟩) (atomRight ⟨10555,by decide⟩) := by
  have hs : atomSpan ⟨10555,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10555,by decide⟩ = (⟨31104041417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10555,by decide⟩ = (⟨60750899,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10555_0_0j0
  · exact n10555_0_0j1
  · exact n10555_0_0j2
  · exact n10555_0_0j3
  · exact n10555_0_0j4
  · exact n10555_0_0j5
  · exact n10555_0_0j6
  · exact n10555_0_0j7
  · exact n10555_0_0j8
  · exact n10555_0_0j9
  · exact n10555_0_0j10
private theorem n10556_0_0j0 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t0
private theorem n10556_0_0j1 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t1
private theorem n10556_0_0j2 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t2
private theorem n10556_0_0j3 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t3
private theorem n10556_0_0j5 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t5
private theorem n10556_0_0j6 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10556_0_0v (fun _ => activeSpan137) n10556_0_0t6
private theorem n10556_0_0j7 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t7
private theorem n10556_0_0j8 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t8
private theorem n10556_0_0j9 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10556_0_0v (by simp) n10556_0_0t9
private theorem n10556_0_0j4 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10556_valid endpointValue10557_valid endpointPass10556_4
private theorem n10556_0_0j10 : SpanFeatureComponent (atomOwner ⟨10556,by decide⟩) 137 (⟨60750899,88473600,by decide,by decide⟩ : ℚ) (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10556_valid endpointValue10557_valid endpointPass10556_10
theorem atomReplay10556 : Numerics.SpanFeatureBounds (atomOwner ⟨10556,by decide⟩) (atomSpan ⟨10556,by decide⟩) (atomLeft ⟨10556,by decide⟩) (atomRight ⟨10556,by decide⟩) := by
  have hs : atomSpan ⟨10556,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10556,by decide⟩ = (⟨60750899,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10556,by decide⟩ = (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10556_0_0j0
  · exact n10556_0_0j1
  · exact n10556_0_0j2
  · exact n10556_0_0j3
  · exact n10556_0_0j4
  · exact n10556_0_0j5
  · exact n10556_0_0j6
  · exact n10556_0_0j7
  · exact n10556_0_0j8
  · exact n10556_0_0j9
  · exact n10556_0_0j10
private theorem n10557_0_0j0 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t0
private theorem n10557_0_0j1 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t1
private theorem n10557_0_0j2 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t2
private theorem n10557_0_0j3 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t3
private theorem n10557_0_0j5 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t5
private theorem n10557_0_0j6 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10557_0_0v (fun _ => activeSpan137) n10557_0_0t6
private theorem n10557_0_0j7 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t7
private theorem n10557_0_0j8 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t8
private theorem n10557_0_0j9 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10557_0_0v (by simp) n10557_0_0t9
private theorem n10557_0_0j4 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10557_valid endpointValue10558_valid endpointPass10557_4
private theorem n10557_0_0j10 : SpanFeatureComponent (atomOwner ⟨10557,by decide⟩) 137 (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10557_valid endpointValue10558_valid endpointPass10557_10
theorem atomReplay10557 : Numerics.SpanFeatureBounds (atomOwner ⟨10557,by decide⟩) (atomSpan ⟨10557,by decide⟩) (atomLeft ⟨10557,by decide⟩) (atomRight ⟨10557,by decide⟩) := by
  have hs : atomSpan ⟨10557,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10557,by decide⟩ = (⟨1152032581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10557,by decide⟩ = (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10557_0_0j0
  · exact n10557_0_0j1
  · exact n10557_0_0j2
  · exact n10557_0_0j3
  · exact n10557_0_0j4
  · exact n10557_0_0j5
  · exact n10557_0_0j6
  · exact n10557_0_0j7
  · exact n10557_0_0j8
  · exact n10557_0_0j9
  · exact n10557_0_0j10
private theorem n10558_0_0j0 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t0
private theorem n10558_0_0j1 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t1
private theorem n10558_0_0j2 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t2
private theorem n10558_0_0j3 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t3
private theorem n10558_0_0j5 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t5
private theorem n10558_0_0j6 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10558_0_0v (fun _ => activeSpan137) n10558_0_0t6
private theorem n10558_0_0j7 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t7
private theorem n10558_0_0j8 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t8
private theorem n10558_0_0j9 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10558_0_0v (by simp) n10558_0_0t9
private theorem n10558_0_0j4 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10558_valid endpointValue10559_valid endpointPass10558_4
private theorem n10558_0_0j10 : SpanFeatureComponent (atomOwner ⟨10558,by decide⟩) 137 (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10558_valid endpointValue10559_valid endpointPass10558_10
theorem atomReplay10558 : Numerics.SpanFeatureBounds (atomOwner ⟨10558,by decide⟩) (atomSpan ⟨10558,by decide⟩) (atomLeft ⟨10558,by decide⟩) (atomRight ⟨10558,by decide⟩) := by
  have hs : atomSpan ⟨10558,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10558,by decide⟩ = (⟨3888162451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10558,by decide⟩ = (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10558_0_0j0
  · exact n10558_0_0j1
  · exact n10558_0_0j2
  · exact n10558_0_0j3
  · exact n10558_0_0j4
  · exact n10558_0_0j5
  · exact n10558_0_0j6
  · exact n10558_0_0j7
  · exact n10558_0_0j8
  · exact n10558_0_0j9
  · exact n10558_0_0j10
private theorem n10559_0_0j0 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t0
private theorem n10559_0_0j1 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t1
private theorem n10559_0_0j2 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t2
private theorem n10559_0_0j3 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t3
private theorem n10559_0_0j5 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t5
private theorem n10559_0_0j6 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10559_0_0v (fun _ => activeSpan137) n10559_0_0t6
private theorem n10559_0_0j7 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t7
private theorem n10559_0_0j8 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t8
private theorem n10559_0_0j9 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10559_0_0v (by simp) n10559_0_0t9
private theorem n10559_0_0j4 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10559_valid endpointValue10560_valid endpointPass10559_4
private theorem n10559_0_0j10 : SpanFeatureComponent (atomOwner ⟨10559,by decide⟩) 137 (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) (⟨18001239,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10559_valid endpointValue10560_valid endpointPass10559_10
theorem atomReplay10559 : Numerics.SpanFeatureBounds (atomOwner ⟨10559,by decide⟩) (atomSpan ⟨10559,by decide⟩) (atomLeft ⟨10559,by decide⟩) (atomRight ⟨10559,by decide⟩) := by
  have hs : atomSpan ⟨10559,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10559,by decide⟩ = (⟨6221144009,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10559,by decide⟩ = (⟨18001239,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10559_0_0j0
  · exact n10559_0_0j1
  · exact n10559_0_0j2
  · exact n10559_0_0j3
  · exact n10559_0_0j4
  · exact n10559_0_0j5
  · exact n10559_0_0j6
  · exact n10559_0_0j7
  · exact n10559_0_0j8
  · exact n10559_0_0j9
  · exact n10559_0_0j10

theorem replayPart329 : CoversIndices AtomReplayed 10528 10560 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10528 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10528
  · intro h
    exact atomReplay10529
  · intro h
    exact atomReplay10530
  · intro h
    exact atomReplay10531
  · intro h
    exact atomReplay10532
  · intro h
    exact atomReplay10533
  · intro h
    exact atomReplay10534
  · intro h
    exact atomReplay10535
  · intro h
    exact atomReplay10536
  · intro h
    exact atomReplay10537
  · intro h
    exact atomReplay10538
  · intro h
    exact atomReplay10539
  · intro h
    exact atomReplay10540
  · intro h
    exact atomReplay10541
  · intro h
    exact atomReplay10542
  · intro h
    exact atomReplay10543
  · intro h
    exact atomReplay10544
  · intro h
    exact atomReplay10545
  · intro h
    exact atomReplay10546
  · intro h
    exact atomReplay10547
  · intro h
    exact atomReplay10548
  · intro h
    exact atomReplay10549
  · intro h
    exact atomReplay10550
  · intro h
    exact atomReplay10551
  · intro h
    exact atomReplay10552
  · intro h
    exact atomReplay10553
  · intro h
    exact atomReplay10554
  · intro h
    exact atomReplay10555
  · intro h
    exact atomReplay10556
  · intro h
    exact atomReplay10557
  · intro h
    exact atomReplay10558
  · intro h
    exact atomReplay10559
end Frankl.CertificateFeature
