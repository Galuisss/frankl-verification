import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part235
import Frankl.CertificateFeatureReplay.Part233
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n7520_0_0j0 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t0
private theorem n7520_0_0j1 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t1
private theorem n7520_0_0j2 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t2
private theorem n7520_0_0j3 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t3
private theorem n7520_0_0j5 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t5
private theorem n7520_0_0j6 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7520_0_0v (fun _ => activeSpan132) n7520_0_0t6
private theorem n7520_0_0j7 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t7
private theorem n7520_0_0j8 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t8
private theorem n7520_0_0j9 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7520_0_0v (by simp) n7520_0_0t9
private theorem n7520_0_0j4 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7520_valid endpointValue7521_valid endpointPass7520_4
private theorem n7520_0_0j10 : SpanFeatureComponent (atomOwner ⟨7520,by decide⟩) 132 (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) (⟨138604357,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7520_valid endpointValue7521_valid endpointPass7520_10
theorem atomReplay7520 : Numerics.SpanFeatureBounds (atomOwner ⟨7520,by decide⟩) (atomSpan ⟨7520,by decide⟩) (atomLeft ⟨7520,by decide⟩) (atomRight ⟨7520,by decide⟩) := by
  have hs : atomSpan ⟨7520,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7520,by decide⟩ = (⟨5987638019,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7520,by decide⟩ = (⟨138604357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7520_0_0j0
  · exact n7520_0_0j1
  · exact n7520_0_0j2
  · exact n7520_0_0j3
  · exact n7520_0_0j4
  · exact n7520_0_0j5
  · exact n7520_0_0j6
  · exact n7520_0_0j7
  · exact n7520_0_0j8
  · exact n7520_0_0j9
  · exact n7520_0_0j10
private theorem n7521_0_0j0 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t0
private theorem n7521_0_0j1 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t1
private theorem n7521_0_0j2 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t2
private theorem n7521_0_0j3 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t3
private theorem n7521_0_0j5 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t5
private theorem n7521_0_0j6 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7521_0_0v (fun _ => activeSpan132) n7521_0_0t6
private theorem n7521_0_0j7 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t7
private theorem n7521_0_0j8 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t8
private theorem n7521_0_0j9 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7521_0_0v (by simp) n7521_0_0t9
private theorem n7521_0_0j4 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7521_valid endpointValue7522_valid endpointPass7521_4
private theorem n7521_0_0j10 : SpanFeatureComponent (atomOwner ⟨7521,by decide⟩) 132 (⟨138604357,209715200,by decide,by decide⟩ : ℚ) (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7521_valid endpointValue7522_valid endpointPass7521_10
theorem atomReplay7521 : Numerics.SpanFeatureBounds (atomOwner ⟨7521,by decide⟩) (atomSpan ⟨7521,by decide⟩) (atomLeft ⟨7521,by decide⟩) (atomRight ⟨7521,by decide⟩) := by
  have hs : atomSpan ⟨7521,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7521,by decide⟩ = (⟨138604357,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7521,by decide⟩ = (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7521_0_0j0
  · exact n7521_0_0j1
  · exact n7521_0_0j2
  · exact n7521_0_0j3
  · exact n7521_0_0j4
  · exact n7521_0_0j5
  · exact n7521_0_0j6
  · exact n7521_0_0j7
  · exact n7521_0_0j8
  · exact n7521_0_0j9
  · exact n7521_0_0j10
private theorem n7522_0_0j0 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t0
private theorem n7522_0_0j1 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t1
private theorem n7522_0_0j2 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t2
private theorem n7522_0_0j3 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t3
private theorem n7522_0_0j5 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t5
private theorem n7522_0_0j6 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7522_0_0v (fun _ => activeSpan132) n7522_0_0t6
private theorem n7522_0_0j7 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t7
private theorem n7522_0_0j8 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t8
private theorem n7522_0_0j9 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7522_0_0v (by simp) n7522_0_0t9
private theorem n7522_0_0j4 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7522_valid endpointValue7523_valid endpointPass7522_4
private theorem n7522_0_0j10 : SpanFeatureComponent (atomOwner ⟨7522,by decide⟩) 132 (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) (⟨467800723,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7522_valid endpointValue7523_valid endpointPass7522_10
theorem atomReplay7522 : Numerics.SpanFeatureBounds (atomOwner ⟨7522,by decide⟩) (atomSpan ⟨7522,by decide⟩) (atomLeft ⟨7522,by decide⟩) (atomRight ⟨7522,by decide⟩) := by
  have hs : atomSpan ⟨7522,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7522,by decide⟩ = (⟨29938893173,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7522,by decide⟩ = (⟨467800723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7522_0_0j0
  · exact n7522_0_0j1
  · exact n7522_0_0j2
  · exact n7522_0_0j3
  · exact n7522_0_0j4
  · exact n7522_0_0j5
  · exact n7522_0_0j6
  · exact n7522_0_0j7
  · exact n7522_0_0j8
  · exact n7522_0_0j9
  · exact n7522_0_0j10
private theorem n7523_0_0j0 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t0
private theorem n7523_0_0j1 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t1
private theorem n7523_0_0j2 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t2
private theorem n7523_0_0j3 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t3
private theorem n7523_0_0j5 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t5
private theorem n7523_0_0j6 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7523_0_0v (fun _ => activeSpan132) n7523_0_0t6
private theorem n7523_0_0j7 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t7
private theorem n7523_0_0j8 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t8
private theorem n7523_0_0j9 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7523_0_0v (by simp) n7523_0_0t9
private theorem n7523_0_0j4 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7523_valid endpointValue7524_valid endpointPass7523_4
private theorem n7523_0_0j10 : SpanFeatureComponent (atomOwner ⟨7523,by decide⟩) 132 (⟨467800723,707788800,by decide,by decide⟩ : ℚ) (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7523_valid endpointValue7524_valid endpointPass7523_10
theorem atomReplay7523 : Numerics.SpanFeatureBounds (atomOwner ⟨7523,by decide⟩) (atomSpan ⟨7523,by decide⟩) (atomLeft ⟨7523,by decide⟩) (atomRight ⟨7523,by decide⟩) := by
  have hs : atomSpan ⟨7523,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7523,by decide⟩ = (⟨467800723,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7523,by decide⟩ = (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7523_0_0j0
  · exact n7523_0_0j1
  · exact n7523_0_0j2
  · exact n7523_0_0j3
  · exact n7523_0_0j4
  · exact n7523_0_0j5
  · exact n7523_0_0j6
  · exact n7523_0_0j7
  · exact n7523_0_0j8
  · exact n7523_0_0j9
  · exact n7523_0_0j10
private theorem n7524_0_0j0 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t0
private theorem n7524_0_0j1 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t1
private theorem n7524_0_0j2 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t2
private theorem n7524_0_0j3 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t3
private theorem n7524_0_0j5 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t5
private theorem n7524_0_0j6 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7524_0_0v (fun _ => activeSpan132) n7524_0_0t6
private theorem n7524_0_0j7 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t7
private theorem n7524_0_0j8 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t8
private theorem n7524_0_0j9 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7524_0_0v (by simp) n7524_0_0t9
private theorem n7524_0_0j4 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7524_valid endpointValue7525_valid endpointPass7524_4
private theorem n7524_0_0j10 : SpanFeatureComponent (atomOwner ⟨7524,by decide⟩) 132 (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7524_valid endpointValue7525_valid endpointPass7524_10
theorem atomReplay7524 : Numerics.SpanFeatureBounds (atomOwner ⟨7524,by decide⟩) (atomSpan ⟨7524,by decide⟩) (atomLeft ⟨7524,by decide⟩) (atomRight ⟨7524,by decide⟩) := by
  have hs : atomSpan ⟨7524,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7524,by decide⟩ = (⟨1108874089,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7524,by decide⟩ = (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7524_0_0j0
  · exact n7524_0_0j1
  · exact n7524_0_0j2
  · exact n7524_0_0j3
  · exact n7524_0_0j4
  · exact n7524_0_0j5
  · exact n7524_0_0j6
  · exact n7524_0_0j7
  · exact n7524_0_0j8
  · exact n7524_0_0j9
  · exact n7524_0_0j10
private theorem n7525_0_0j0 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t0
private theorem n7525_0_0j1 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t1
private theorem n7525_0_0j2 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t2
private theorem n7525_0_0j3 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t3
private theorem n7525_0_0j5 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t5
private theorem n7525_0_0j6 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7525_0_0v (fun _ => activeSpan132) n7525_0_0t6
private theorem n7525_0_0j7 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t7
private theorem n7525_0_0j8 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t8
private theorem n7525_0_0j9 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7525_0_0v (by simp) n7525_0_0t9
private theorem n7525_0_0j4 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7525_valid endpointValue7526_valid endpointPass7525_4
private theorem n7525_0_0j10 : SpanFeatureComponent (atomOwner ⟨7525,by decide⟩) 132 (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7525_valid endpointValue7526_valid endpointPass7525_10
theorem atomReplay7525 : Numerics.SpanFeatureBounds (atomOwner ⟨7525,by decide⟩) (atomSpan ⟨7525,by decide⟩) (atomLeft ⟨7525,by decide⟩) (atomRight ⟨7525,by decide⟩) := by
  have hs : atomSpan ⟨7525,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7525,by decide⟩ = (⟨748498889,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7525,by decide⟩ = (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7525_0_0j0
  · exact n7525_0_0j1
  · exact n7525_0_0j2
  · exact n7525_0_0j3
  · exact n7525_0_0j4
  · exact n7525_0_0j5
  · exact n7525_0_0j6
  · exact n7525_0_0j7
  · exact n7525_0_0j8
  · exact n7525_0_0j9
  · exact n7525_0_0j10
private theorem n7526_0_0j0 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t0
private theorem n7526_0_0j1 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t1
private theorem n7526_0_0j2 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t2
private theorem n7526_0_0j3 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t3
private theorem n7526_0_0j5 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t5
private theorem n7526_0_0j6 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7526_0_0v (fun _ => activeSpan132) n7526_0_0t6
private theorem n7526_0_0j7 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t7
private theorem n7526_0_0j8 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t8
private theorem n7526_0_0j9 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7526_0_0v (by simp) n7526_0_0t9
private theorem n7526_0_0j4 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7526_valid endpointValue7527_valid endpointPass7526_4
private theorem n7526_0_0j10 : SpanFeatureComponent (atomOwner ⟨7526,by decide⟩) 132 (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) (⟨2165847,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7526_valid endpointValue7527_valid endpointPass7526_10
theorem atomReplay7526 : Numerics.SpanFeatureBounds (atomOwner ⟨7526,by decide⟩) (atomSpan ⟨7526,by decide⟩) (atomLeft ⟨7526,by decide⟩) (atomRight ⟨7526,by decide⟩) := by
  have hs : atomSpan ⟨7526,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7526,by decide⟩ = (⟨29940311737,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7526,by decide⟩ = (⟨2165847,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7526_0_0j0
  · exact n7526_0_0j1
  · exact n7526_0_0j2
  · exact n7526_0_0j3
  · exact n7526_0_0j4
  · exact n7526_0_0j5
  · exact n7526_0_0j6
  · exact n7526_0_0j7
  · exact n7526_0_0j8
  · exact n7526_0_0j9
  · exact n7526_0_0j10
private theorem n7527_0_0j0 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t0
private theorem n7527_0_0j1 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t1
private theorem n7527_0_0j2 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t2
private theorem n7527_0_0j3 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t3
private theorem n7527_0_0j5 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t5
private theorem n7527_0_0j6 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7527_0_0v (fun _ => activeSpan132) n7527_0_0t6
private theorem n7527_0_0j7 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t7
private theorem n7527_0_0j8 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t8
private theorem n7527_0_0j9 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7527_0_0v (by simp) n7527_0_0t9
private theorem n7527_0_0j4 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7527_valid endpointValue7528_valid endpointPass7527_4
private theorem n7527_0_0j10 : SpanFeatureComponent (atomOwner ⟨7527,by decide⟩) 132 (⟨2165847,3276800,by decide,by decide⟩ : ℚ) (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7527_valid endpointValue7528_valid endpointPass7527_10
theorem atomReplay7527 : Numerics.SpanFeatureBounds (atomOwner ⟨7527,by decide⟩) (atomSpan ⟨7527,by decide⟩) (atomLeft ⟨7527,by decide⟩) (atomRight ⟨7527,by decide⟩) := by
  have hs : atomSpan ⟨7527,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7527,by decide⟩ = (⟨2165847,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7527,by decide⟩ = (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7527_0_0j0
  · exact n7527_0_0j1
  · exact n7527_0_0j2
  · exact n7527_0_0j3
  · exact n7527_0_0j4
  · exact n7527_0_0j5
  · exact n7527_0_0j6
  · exact n7527_0_0j7
  · exact n7527_0_0j8
  · exact n7527_0_0j9
  · exact n7527_0_0j10
private theorem n7528_0_0j0 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t0
private theorem n7528_0_0j1 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t1
private theorem n7528_0_0j2 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t2
private theorem n7528_0_0j3 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t3
private theorem n7528_0_0j5 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t5
private theorem n7528_0_0j6 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7528_0_0v (fun _ => activeSpan132) n7528_0_0t6
private theorem n7528_0_0j7 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t7
private theorem n7528_0_0j8 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t8
private theorem n7528_0_0j9 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7528_0_0v (by simp) n7528_0_0t9
private theorem n7528_0_0j4 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7528_valid endpointValue7529_valid endpointPass7528_4
private theorem n7528_0_0j10 : SpanFeatureComponent (atomOwner ⟨7528,by decide⟩) 132 (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7528_valid endpointValue7529_valid endpointPass7528_10
theorem atomReplay7528 : Numerics.SpanFeatureBounds (atomOwner ⟨7528,by decide⟩) (atomSpan ⟨7528,by decide⟩) (atomLeft ⟨7528,by decide⟩) (atomRight ⟨7528,by decide⟩) := by
  have hs : atomSpan ⟨7528,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7528,by decide⟩ = (⟨29941027127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7528,by decide⟩ = (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7528_0_0j0
  · exact n7528_0_0j1
  · exact n7528_0_0j2
  · exact n7528_0_0j3
  · exact n7528_0_0j4
  · exact n7528_0_0j5
  · exact n7528_0_0j6
  · exact n7528_0_0j7
  · exact n7528_0_0j8
  · exact n7528_0_0j9
  · exact n7528_0_0j10
private theorem n7529_0_0j0 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t0
private theorem n7529_0_0j1 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t1
private theorem n7529_0_0j2 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t2
private theorem n7529_0_0j3 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t3
private theorem n7529_0_0j5 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t5
private theorem n7529_0_0j6 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7529_0_0v (fun _ => activeSpan132) n7529_0_0t6
private theorem n7529_0_0j7 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t7
private theorem n7529_0_0j8 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t8
private theorem n7529_0_0j9 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7529_0_0v (by simp) n7529_0_0t9
private theorem n7529_0_0j4 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7529_valid endpointValue7530_valid endpointPass7529_4
private theorem n7529_0_0j10 : SpanFeatureComponent (atomOwner ⟨7529,by decide⟩) 132 (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) (⟨44358143,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7529_valid endpointValue7530_valid endpointPass7529_10
theorem atomReplay7529 : Numerics.SpanFeatureBounds (atomOwner ⟨7529,by decide⟩) (atomSpan ⟨7529,by decide⟩) (atomLeft ⟨7529,by decide⟩) (atomRight ⟨7529,by decide⟩) := by
  have hs : atomSpan ⟨7529,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7529,by decide⟩ = (⟨3742673291,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7529,by decide⟩ = (⟨44358143,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7529_0_0j0
  · exact n7529_0_0j1
  · exact n7529_0_0j2
  · exact n7529_0_0j3
  · exact n7529_0_0j4
  · exact n7529_0_0j5
  · exact n7529_0_0j6
  · exact n7529_0_0j7
  · exact n7529_0_0j8
  · exact n7529_0_0j9
  · exact n7529_0_0j10
private theorem n7530_0_0j0 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t0
private theorem n7530_0_0j1 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t1
private theorem n7530_0_0j2 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t2
private theorem n7530_0_0j3 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t3
private theorem n7530_0_0j5 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t5
private theorem n7530_0_0j6 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7530_0_0v (fun _ => activeSpan132) n7530_0_0t6
private theorem n7530_0_0j7 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t7
private theorem n7530_0_0j8 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t8
private theorem n7530_0_0j9 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7530_0_0v (by simp) n7530_0_0t9
private theorem n7530_0_0j4 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7530_valid endpointValue7531_valid endpointPass7530_4
private theorem n7530_0_0j10 : SpanFeatureComponent (atomOwner ⟨7530,by decide⟩) 132 (⟨44358143,67108864,by decide,by decide⟩ : ℚ) (⟨467845433,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7530_valid endpointValue7531_valid endpointPass7530_10
theorem atomReplay7530 : Numerics.SpanFeatureBounds (atomOwner ⟨7530,by decide⟩) (atomSpan ⟨7530,by decide⟩) (atomLeft ⟨7530,by decide⟩) (atomRight ⟨7530,by decide⟩) := by
  have hs : atomSpan ⟨7530,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7530,by decide⟩ = (⟨44358143,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7530,by decide⟩ = (⟨467845433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7530_0_0j0
  · exact n7530_0_0j1
  · exact n7530_0_0j2
  · exact n7530_0_0j3
  · exact n7530_0_0j4
  · exact n7530_0_0j5
  · exact n7530_0_0j6
  · exact n7530_0_0j7
  · exact n7530_0_0j8
  · exact n7530_0_0j9
  · exact n7530_0_0j10
private theorem n7531_0_0j0 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t0
private theorem n7531_0_0j1 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t1
private theorem n7531_0_0j2 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t2
private theorem n7531_0_0j3 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t3
private theorem n7531_0_0j5 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t5
private theorem n7531_0_0j6 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7531_0_0v (fun _ => activeSpan132) n7531_0_0t6
private theorem n7531_0_0j7 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t7
private theorem n7531_0_0j8 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t8
private theorem n7531_0_0j9 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7531_0_0v (by simp) n7531_0_0t9
private theorem n7531_0_0j4 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7531_valid endpointValue7532_valid endpointPass7531_4
private theorem n7531_0_0j10 : SpanFeatureComponent (atomOwner ⟨7531,by decide⟩) 132 (⟨467845433,707788800,by decide,by decide⟩ : ℚ) (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7531_valid endpointValue7532_valid endpointPass7531_10
theorem atomReplay7531 : Numerics.SpanFeatureBounds (atomOwner ⟨7531,by decide⟩) (atomSpan ⟨7531,by decide⟩) (atomLeft ⟨7531,by decide⟩) (atomRight ⟨7531,by decide⟩) := by
  have hs : atomSpan ⟨7531,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7531,by decide⟩ = (⟨467845433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7531,by decide⟩ = (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7531_0_0j0
  · exact n7531_0_0j1
  · exact n7531_0_0j2
  · exact n7531_0_0j3
  · exact n7531_0_0j4
  · exact n7531_0_0j5
  · exact n7531_0_0j6
  · exact n7531_0_0j7
  · exact n7531_0_0j8
  · exact n7531_0_0j9
  · exact n7531_0_0j10
private theorem n7532_0_0j0 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t0
private theorem n7532_0_0j1 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t1
private theorem n7532_0_0j2 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t2
private theorem n7532_0_0j3 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t3
private theorem n7532_0_0j5 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t5
private theorem n7532_0_0j6 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7532_0_0v (fun _ => activeSpan132) n7532_0_0t6
private theorem n7532_0_0j7 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t7
private theorem n7532_0_0j8 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t8
private theorem n7532_0_0j9 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7532_0_0v (by simp) n7532_0_0t9
private theorem n7532_0_0j4 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7532_valid endpointValue7533_valid endpointPass7532_4
private theorem n7532_0_0j10 : SpanFeatureComponent (atomOwner ⟨7532,by decide⟩) 132 (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) (⟨138624227,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7532_valid endpointValue7533_valid endpointPass7532_10
theorem atomReplay7532 : Numerics.SpanFeatureBounds (atomOwner ⟨7532,by decide⟩) (atomSpan ⟨7532,by decide⟩) (atomLeft ⟨7532,by decide⟩) (atomRight ⟨7532,by decide⟩) := by
  have hs : atomSpan ⟨7532,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7532,by decide⟩ = (⟨29942469883,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7532,by decide⟩ = (⟨138624227,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7532_0_0j0
  · exact n7532_0_0j1
  · exact n7532_0_0j2
  · exact n7532_0_0j3
  · exact n7532_0_0j4
  · exact n7532_0_0j5
  · exact n7532_0_0j6
  · exact n7532_0_0j7
  · exact n7532_0_0j8
  · exact n7532_0_0j9
  · exact n7532_0_0j10
private theorem n7533_0_0j0 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t0
private theorem n7533_0_0j1 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t1
private theorem n7533_0_0j2 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t2
private theorem n7533_0_0j3 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t3
private theorem n7533_0_0j5 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t5
private theorem n7533_0_0j6 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7533_0_0v (fun _ => activeSpan132) n7533_0_0t6
private theorem n7533_0_0j7 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t7
private theorem n7533_0_0j8 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t8
private theorem n7533_0_0j9 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7533_0_0v (by simp) n7533_0_0t9
private theorem n7533_0_0j4 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7533_valid endpointValue7534_valid endpointPass7533_4
private theorem n7533_0_0j10 : SpanFeatureComponent (atomOwner ⟨7533,by decide⟩) 132 (⟨138624227,209715200,by decide,by decide⟩ : ℚ) (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7533_valid endpointValue7534_valid endpointPass7533_10
theorem atomReplay7533 : Numerics.SpanFeatureBounds (atomOwner ⟨7533,by decide⟩) (atomSpan ⟨7533,by decide⟩) (atomLeft ⟨7533,by decide⟩) (atomRight ⟨7533,by decide⟩) := by
  have hs : atomSpan ⟨7533,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7533,by decide⟩ = (⟨138624227,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7533,by decide⟩ = (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7533_0_0j0
  · exact n7533_0_0j1
  · exact n7533_0_0j2
  · exact n7533_0_0j3
  · exact n7533_0_0j4
  · exact n7533_0_0j5
  · exact n7533_0_0j6
  · exact n7533_0_0j7
  · exact n7533_0_0j8
  · exact n7533_0_0j9
  · exact n7533_0_0j10
private theorem n7534_0_0j0 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t0
private theorem n7534_0_0j1 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t1
private theorem n7534_0_0j2 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t2
private theorem n7534_0_0j3 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t3
private theorem n7534_0_0j5 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t5
private theorem n7534_0_0j6 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7534_0_0v (fun _ => activeSpan132) n7534_0_0t6
private theorem n7534_0_0j7 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t7
private theorem n7534_0_0j8 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t8
private theorem n7534_0_0j9 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7534_0_0v (by simp) n7534_0_0t9
private theorem n7534_0_0j4 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7534_valid endpointValue7535_valid endpointPass7534_4
private theorem n7534_0_0j10 : SpanFeatureComponent (atomOwner ⟨7534,by decide⟩) 132 (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) (⟨182761,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7534_valid endpointValue7535_valid endpointPass7534_10
theorem atomReplay7534 : Numerics.SpanFeatureBounds (atomOwner ⟨7534,by decide⟩) (atomSpan ⟨7534,by decide⟩) (atomLeft ⟨7534,by decide⟩) (atomRight ⟨7534,by decide⟩) := by
  have hs : atomSpan ⟨7534,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7534,by decide⟩ = (⟨29943197153,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7534,by decide⟩ = (⟨182761,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7534_0_0j0
  · exact n7534_0_0j1
  · exact n7534_0_0j2
  · exact n7534_0_0j3
  · exact n7534_0_0j4
  · exact n7534_0_0j5
  · exact n7534_0_0j6
  · exact n7534_0_0j7
  · exact n7534_0_0j8
  · exact n7534_0_0j9
  · exact n7534_0_0j10
private theorem n7535_0_0j0 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t0
private theorem n7535_0_0j1 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t1
private theorem n7535_0_0j2 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t2
private theorem n7535_0_0j3 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t3
private theorem n7535_0_0j5 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t5
private theorem n7535_0_0j6 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7535_0_0v (fun _ => activeSpan132) n7535_0_0t6
private theorem n7535_0_0j7 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t7
private theorem n7535_0_0j8 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t8
private theorem n7535_0_0j9 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7535_0_0v (by simp) n7535_0_0t9
private theorem n7535_0_0j4 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7535_valid endpointValue7536_valid endpointPass7535_4
private theorem n7535_0_0j10 : SpanFeatureComponent (atomOwner ⟨7535,by decide⟩) 132 (⟨182761,276480,by decide,by decide⟩ : ℚ) (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7535_valid endpointValue7536_valid endpointPass7535_10
theorem atomReplay7535 : Numerics.SpanFeatureBounds (atomOwner ⟨7535,by decide⟩) (atomSpan ⟨7535,by decide⟩) (atomLeft ⟨7535,by decide⟩) (atomRight ⟨7535,by decide⟩) := by
  have hs : atomSpan ⟨7535,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7535,by decide⟩ = (⟨182761,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7535,by decide⟩ = (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7535_0_0j0
  · exact n7535_0_0j1
  · exact n7535_0_0j2
  · exact n7535_0_0j3
  · exact n7535_0_0j4
  · exact n7535_0_0j5
  · exact n7535_0_0j6
  · exact n7535_0_0j7
  · exact n7535_0_0j8
  · exact n7535_0_0j9
  · exact n7535_0_0j10
private theorem n7536_0_0j0 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t0
private theorem n7536_0_0j1 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t1
private theorem n7536_0_0j2 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t2
private theorem n7536_0_0j3 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t3
private theorem n7536_0_0j5 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t5
private theorem n7536_0_0j6 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7536_0_0v (fun _ => activeSpan132) n7536_0_0t6
private theorem n7536_0_0j7 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t7
private theorem n7536_0_0j8 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t8
private theorem n7536_0_0j9 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7536_0_0v (by simp) n7536_0_0t9
private theorem n7536_0_0j4 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7536_valid endpointValue7537_valid endpointPass7536_4
private theorem n7536_0_0j10 : SpanFeatureComponent (atomOwner ⟨7536,by decide⟩) 132 (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7536_valid endpointValue7537_valid endpointPass7536_10
theorem atomReplay7536 : Numerics.SpanFeatureBounds (atomOwner ⟨7536,by decide⟩) (atomSpan ⟨7536,by decide⟩) (atomLeft ⟨7536,by decide⟩) (atomRight ⟨7536,by decide⟩) := by
  have hs : atomSpan ⟨7536,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7536,by decide⟩ = (⟨1109034381,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7536,by decide⟩ = (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7536_0_0j0
  · exact n7536_0_0j1
  · exact n7536_0_0j2
  · exact n7536_0_0j3
  · exact n7536_0_0j4
  · exact n7536_0_0j5
  · exact n7536_0_0j6
  · exact n7536_0_0j7
  · exact n7536_0_0j8
  · exact n7536_0_0j9
  · exact n7536_0_0j10
private theorem n7537_0_0j0 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t0
private theorem n7537_0_0j1 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t1
private theorem n7537_0_0j2 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t2
private theorem n7537_0_0j3 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t3
private theorem n7537_0_0j5 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t5
private theorem n7537_0_0j6 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7537_0_0v (fun _ => activeSpan132) n7537_0_0t6
private theorem n7537_0_0j7 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t7
private theorem n7537_0_0j8 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t8
private theorem n7537_0_0j9 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7537_0_0v (by simp) n7537_0_0t9
private theorem n7537_0_0j4 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7537_valid endpointValue7538_valid endpointPass7537_4
private theorem n7537_0_0j10 : SpanFeatureComponent (atomOwner ⟨7537,by decide⟩) 132 (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7537_valid endpointValue7538_valid endpointPass7537_10
theorem atomReplay7537 : Numerics.SpanFeatureBounds (atomOwner ⟨7537,by decide⟩) (atomSpan ⟨7537,by decide⟩) (atomLeft ⟨7537,by decide⟩) (atomRight ⟨7537,by decide⟩) := by
  have hs : atomSpan ⟨7537,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7537,by decide⟩ = (⟨3743036911,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7537,by decide⟩ = (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7537_0_0j0
  · exact n7537_0_0j1
  · exact n7537_0_0j2
  · exact n7537_0_0j3
  · exact n7537_0_0j4
  · exact n7537_0_0j5
  · exact n7537_0_0j6
  · exact n7537_0_0j7
  · exact n7537_0_0j8
  · exact n7537_0_0j9
  · exact n7537_0_0j10
private theorem n7538_0_0j0 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t0
private theorem n7538_0_0j1 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t1
private theorem n7538_0_0j2 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t2
private theorem n7538_0_0j3 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t3
private theorem n7538_0_0j5 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t5
private theorem n7538_0_0j6 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7538_0_0v (fun _ => activeSpan132) n7538_0_0t6
private theorem n7538_0_0j7 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t7
private theorem n7538_0_0j8 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t8
private theorem n7538_0_0j9 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7538_0_0v (by simp) n7538_0_0t9
private theorem n7538_0_0j4 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7538_valid endpointValue7539_valid endpointPass7538_4
private theorem n7538_0_0j10 : SpanFeatureComponent (atomOwner ⟨7538,by decide⟩) 132 (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) (⟨17329301,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7538_valid endpointValue7539_valid endpointPass7538_10
theorem atomReplay7538 : Numerics.SpanFeatureBounds (atomOwner ⟨7538,by decide⟩) (atomSpan ⟨7538,by decide⟩) (atomLeft ⟨7538,by decide⟩) (atomRight ⟨7538,by decide⟩) := by
  have hs : atomSpan ⟨7538,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7538,by decide⟩ = (⟨29944663237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7538,by decide⟩ = (⟨17329301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7538_0_0j0
  · exact n7538_0_0j1
  · exact n7538_0_0j2
  · exact n7538_0_0j3
  · exact n7538_0_0j4
  · exact n7538_0_0j5
  · exact n7538_0_0j6
  · exact n7538_0_0j7
  · exact n7538_0_0j8
  · exact n7538_0_0j9
  · exact n7538_0_0j10
private theorem n7539_0_0j0 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t0
private theorem n7539_0_0j1 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t1
private theorem n7539_0_0j2 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t2
private theorem n7539_0_0j3 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t3
private theorem n7539_0_0j5 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t5
private theorem n7539_0_0j6 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7539_0_0v (fun _ => activeSpan132) n7539_0_0t6
private theorem n7539_0_0j7 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t7
private theorem n7539_0_0j8 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t8
private theorem n7539_0_0j9 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7539_0_0v (by simp) n7539_0_0t9
private theorem n7539_0_0j4 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7539_valid endpointValue7540_valid endpointPass7539_4
private theorem n7539_0_0j10 : SpanFeatureComponent (atomOwner ⟨7539,by decide⟩) 132 (⟨17329301,26214400,by decide,by decide⟩ : ℚ) (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7539_valid endpointValue7540_valid endpointPass7539_10
theorem atomReplay7539 : Numerics.SpanFeatureBounds (atomOwner ⟨7539,by decide⟩) (atomSpan ⟨7539,by decide⟩) (atomLeft ⟨7539,by decide⟩) (atomRight ⟨7539,by decide⟩) := by
  have hs : atomSpan ⟨7539,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7539,by decide⟩ = (⟨17329301,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7539,by decide⟩ = (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7539_0_0j0
  · exact n7539_0_0j1
  · exact n7539_0_0j2
  · exact n7539_0_0j3
  · exact n7539_0_0j4
  · exact n7539_0_0j5
  · exact n7539_0_0j6
  · exact n7539_0_0j7
  · exact n7539_0_0j8
  · exact n7539_0_0j9
  · exact n7539_0_0j10
private theorem n7540_0_0j0 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t0
private theorem n7540_0_0j1 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t1
private theorem n7540_0_0j2 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t2
private theorem n7540_0_0j3 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t3
private theorem n7540_0_0j5 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t5
private theorem n7540_0_0j6 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7540_0_0v (fun _ => activeSpan132) n7540_0_0t6
private theorem n7540_0_0j7 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t7
private theorem n7540_0_0j8 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t8
private theorem n7540_0_0j9 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7540_0_0v (by simp) n7540_0_0t9
private theorem n7540_0_0j4 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7540_valid endpointValue7541_valid endpointPass7540_4
private theorem n7540_0_0j10 : SpanFeatureComponent (atomOwner ⟨7540,by decide⟩) 132 (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7540_valid endpointValue7541_valid endpointPass7540_10
theorem atomReplay7540 : Numerics.SpanFeatureBounds (atomOwner ⟨7540,by decide⟩) (atomSpan ⟨7540,by decide⟩) (atomLeft ⟨7540,by decide⟩) (atomRight ⟨7540,by decide⟩) := by
  have hs : atomSpan ⟨7540,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7540,by decide⟩ = (⟨5989080391,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7540,by decide⟩ = (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7540_0_0j0
  · exact n7540_0_0j1
  · exact n7540_0_0j2
  · exact n7540_0_0j3
  · exact n7540_0_0j4
  · exact n7540_0_0j5
  · exact n7540_0_0j6
  · exact n7540_0_0j7
  · exact n7540_0_0j8
  · exact n7540_0_0j9
  · exact n7540_0_0j10
private theorem n7541_0_0j0 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t0
private theorem n7541_0_0j1 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t1
private theorem n7541_0_0j2 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t2
private theorem n7541_0_0j3 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t3
private theorem n7541_0_0j5 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t5
private theorem n7541_0_0j6 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7541_0_0v (fun _ => activeSpan132) n7541_0_0t6
private theorem n7541_0_0j7 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t7
private theorem n7541_0_0j8 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t8
private theorem n7541_0_0j9 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7541_0_0v (by simp) n7541_0_0t9
private theorem n7541_0_0j4 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7541_valid endpointValue7542_valid endpointPass7541_4
private theorem n7541_0_0j10 : SpanFeatureComponent (atomOwner ⟨7541,by decide⟩) 132 (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7541_valid endpointValue7542_valid endpointPass7541_10
theorem atomReplay7541 : Numerics.SpanFeatureBounds (atomOwner ⟨7541,by decide⟩) (atomSpan ⟨7541,by decide⟩) (atomLeft ⟨7541,by decide⟩) (atomRight ⟨7541,by decide⟩) := by
  have hs : atomSpan ⟨7541,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7541,by decide⟩ = (⟨3743221589,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7541,by decide⟩ = (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7541_0_0j0
  · exact n7541_0_0j1
  · exact n7541_0_0j2
  · exact n7541_0_0j3
  · exact n7541_0_0j4
  · exact n7541_0_0j5
  · exact n7541_0_0j6
  · exact n7541_0_0j7
  · exact n7541_0_0j8
  · exact n7541_0_0j9
  · exact n7541_0_0j10
private theorem n7542_0_0j0 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t0
private theorem n7542_0_0j1 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t1
private theorem n7542_0_0j2 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t2
private theorem n7542_0_0j3 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t3
private theorem n7542_0_0j5 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t5
private theorem n7542_0_0j6 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7542_0_0v (fun _ => activeSpan132) n7542_0_0t6
private theorem n7542_0_0j7 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t7
private theorem n7542_0_0j8 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t8
private theorem n7542_0_0j9 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7542_0_0v (by simp) n7542_0_0t9
private theorem n7542_0_0j4 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7542_valid endpointValue7543_valid endpointPass7542_4
private theorem n7542_0_0j10 : SpanFeatureComponent (atomOwner ⟨7542,by decide⟩) 132 (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) (⟨58489291,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7542_valid endpointValue7543_valid endpointPass7542_10
theorem atomReplay7542 : Numerics.SpanFeatureBounds (atomOwner ⟨7542,by decide⟩) (atomSpan ⟨7542,by decide⟩) (atomLeft ⟨7542,by decide⟩) (atomRight ⟨7542,by decide⟩) := by
  have hs : atomSpan ⟨7542,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7542,by decide⟩ = (⟨1109116459,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7542,by decide⟩ = (⟨58489291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7542_0_0j0
  · exact n7542_0_0j1
  · exact n7542_0_0j2
  · exact n7542_0_0j3
  · exact n7542_0_0j4
  · exact n7542_0_0j5
  · exact n7542_0_0j6
  · exact n7542_0_0j7
  · exact n7542_0_0j8
  · exact n7542_0_0j9
  · exact n7542_0_0j10
private theorem n7543_0_0j0 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t0
private theorem n7543_0_0j1 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t1
private theorem n7543_0_0j2 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t2
private theorem n7543_0_0j3 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t3
private theorem n7543_0_0j5 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t5
private theorem n7543_0_0j6 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7543_0_0v (fun _ => activeSpan132) n7543_0_0t6
private theorem n7543_0_0j7 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t7
private theorem n7543_0_0j8 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t8
private theorem n7543_0_0j9 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7543_0_0v (by simp) n7543_0_0t9
private theorem n7543_0_0j4 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7543_valid endpointValue7544_valid endpointPass7543_4
private theorem n7543_0_0j10 : SpanFeatureComponent (atomOwner ⟨7543,by decide⟩) 132 (⟨58489291,88473600,by decide,by decide⟩ : ℚ) (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7543_valid endpointValue7544_valid endpointPass7543_10
theorem atomReplay7543 : Numerics.SpanFeatureBounds (atomOwner ⟨7543,by decide⟩) (atomSpan ⟨7543,by decide⟩) (atomLeft ⟨7543,by decide⟩) (atomRight ⟨7543,by decide⟩) := by
  have hs : atomSpan ⟨7543,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7543,by decide⟩ = (⟨58489291,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7543,by decide⟩ = (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7543_0_0j0
  · exact n7543_0_0j1
  · exact n7543_0_0j2
  · exact n7543_0_0j3
  · exact n7543_0_0j4
  · exact n7543_0_0j5
  · exact n7543_0_0j6
  · exact n7543_0_0j7
  · exact n7543_0_0j8
  · exact n7543_0_0j9
  · exact n7543_0_0j10
private theorem n7544_0_0j0 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t0
private theorem n7544_0_0j1 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t1
private theorem n7544_0_0j2 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t2
private theorem n7544_0_0j3 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t3
private theorem n7544_0_0j5 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t5
private theorem n7544_0_0j6 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7544_0_0v (fun _ => activeSpan132) n7544_0_0t6
private theorem n7544_0_0j7 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t7
private theorem n7544_0_0j8 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t8
private theorem n7544_0_0j9 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7544_0_0v (by simp) n7544_0_0t9
private theorem n7544_0_0j4 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7544_valid endpointValue7545_valid endpointPass7544_4
private theorem n7544_0_0j10 : SpanFeatureComponent (atomOwner ⟨7544,by decide⟩) 132 (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) (⟨27728949,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7544_valid endpointValue7545_valid endpointPass7544_10
theorem atomReplay7544 : Numerics.SpanFeatureBounds (atomOwner ⟨7544,by decide⟩) (atomSpan ⟨7544,by decide⟩) (atomLeft ⟨7544,by decide⟩) (atomRight ⟨7544,by decide⟩) := by
  have hs : atomSpan ⟨7544,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7544,by decide⟩ = (⟨29946890503,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7544,by decide⟩ = (⟨27728949,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7544_0_0j0
  · exact n7544_0_0j1
  · exact n7544_0_0j2
  · exact n7544_0_0j3
  · exact n7544_0_0j4
  · exact n7544_0_0j5
  · exact n7544_0_0j6
  · exact n7544_0_0j7
  · exact n7544_0_0j8
  · exact n7544_0_0j9
  · exact n7544_0_0j10
private theorem n7545_0_0j0 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t0
private theorem n7545_0_0j1 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t1
private theorem n7545_0_0j2 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t2
private theorem n7545_0_0j3 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t3
private theorem n7545_0_0j5 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t5
private theorem n7545_0_0j6 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7545_0_0v (fun _ => activeSpan132) n7545_0_0t6
private theorem n7545_0_0j7 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t7
private theorem n7545_0_0j8 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t8
private theorem n7545_0_0j9 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7545_0_0v (by simp) n7545_0_0t9
private theorem n7545_0_0j4 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7545_valid endpointValue7546_valid endpointPass7545_4
private theorem n7545_0_0j10 : SpanFeatureComponent (atomOwner ⟨7545,by decide⟩) 132 (⟨27728949,41943040,by decide,by decide⟩ : ℚ) (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7545_valid endpointValue7546_valid endpointPass7545_10
theorem atomReplay7545 : Numerics.SpanFeatureBounds (atomOwner ⟨7545,by decide⟩) (atomSpan ⟨7545,by decide⟩) (atomLeft ⟨7545,by decide⟩) (atomRight ⟨7545,by decide⟩) := by
  have hs : atomSpan ⟨7545,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7545,by decide⟩ = (⟨27728949,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7545,by decide⟩ = (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7545_0_0j0
  · exact n7545_0_0j1
  · exact n7545_0_0j2
  · exact n7545_0_0j3
  · exact n7545_0_0j4
  · exact n7545_0_0j5
  · exact n7545_0_0j6
  · exact n7545_0_0j7
  · exact n7545_0_0j8
  · exact n7545_0_0j9
  · exact n7545_0_0j10
private theorem n7546_0_0j0 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t0
private theorem n7546_0_0j1 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t1
private theorem n7546_0_0j2 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t2
private theorem n7546_0_0j3 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t3
private theorem n7546_0_0j5 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t5
private theorem n7546_0_0j6 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7546_0_0v (fun _ => activeSpan132) n7546_0_0t6
private theorem n7546_0_0j7 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t7
private theorem n7546_0_0j8 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t8
private theorem n7546_0_0j9 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7546_0_0v (by simp) n7546_0_0t9
private theorem n7546_0_0j4 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7546_valid endpointValue7547_valid endpointPass7546_4
private theorem n7546_0_0j10 : SpanFeatureComponent (atomOwner ⟨7546,by decide⟩) 132 (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) (⟨467937757,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7546_valid endpointValue7547_valid endpointPass7546_10
theorem atomReplay7546 : Numerics.SpanFeatureBounds (atomOwner ⟨7546,by decide⟩) (atomSpan ⟨7546,by decide⟩) (atomLeft ⟨7546,by decide⟩) (atomRight ⟨7546,by decide⟩) := by
  have hs : atomSpan ⟨7546,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7546,by decide⟩ = (⟨29947640237,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7546,by decide⟩ = (⟨467937757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7546_0_0j0
  · exact n7546_0_0j1
  · exact n7546_0_0j2
  · exact n7546_0_0j3
  · exact n7546_0_0j4
  · exact n7546_0_0j5
  · exact n7546_0_0j6
  · exact n7546_0_0j7
  · exact n7546_0_0j8
  · exact n7546_0_0j9
  · exact n7546_0_0j10
private theorem n7547_0_0j0 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t0
private theorem n7547_0_0j1 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t1
private theorem n7547_0_0j2 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t2
private theorem n7547_0_0j3 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t3
private theorem n7547_0_0j5 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t5
private theorem n7547_0_0j6 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7547_0_0v (fun _ => activeSpan132) n7547_0_0t6
private theorem n7547_0_0j7 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t7
private theorem n7547_0_0j8 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t8
private theorem n7547_0_0j9 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7547_0_0v (by simp) n7547_0_0t9
private theorem n7547_0_0j4 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7547_valid endpointValue7548_valid endpointPass7547_4
private theorem n7547_0_0j10 : SpanFeatureComponent (atomOwner ⟨7547,by decide⟩) 132 (⟨467937757,707788800,by decide,by decide⟩ : ℚ) (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7547_valid endpointValue7548_valid endpointPass7547_10
theorem atomReplay7547 : Numerics.SpanFeatureBounds (atomOwner ⟨7547,by decide⟩) (atomSpan ⟨7547,by decide⟩) (atomLeft ⟨7547,by decide⟩) (atomRight ⟨7547,by decide⟩) := by
  have hs : atomSpan ⟨7547,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7547,by decide⟩ = (⟨467937757,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7547,by decide⟩ = (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7547_0_0j0
  · exact n7547_0_0j1
  · exact n7547_0_0j2
  · exact n7547_0_0j3
  · exact n7547_0_0j4
  · exact n7547_0_0j5
  · exact n7547_0_0j6
  · exact n7547_0_0j7
  · exact n7547_0_0j8
  · exact n7547_0_0j9
  · exact n7547_0_0j10
private theorem n7548_0_0j0 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t0
private theorem n7548_0_0j1 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t1
private theorem n7548_0_0j2 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t2
private theorem n7548_0_0j3 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t3
private theorem n7548_0_0j5 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t5
private theorem n7548_0_0j6 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7548_0_0v (fun _ => activeSpan132) n7548_0_0t6
private theorem n7548_0_0j7 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t7
private theorem n7548_0_0j8 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t8
private theorem n7548_0_0j9 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7548_0_0v (by simp) n7548_0_0t9
private theorem n7548_0_0j4 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7548_valid endpointValue7549_valid endpointPass7548_4
private theorem n7548_0_0j10 : SpanFeatureComponent (atomOwner ⟨7548,by decide⟩) 132 (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7548_valid endpointValue7549_valid endpointPass7548_10
theorem atomReplay7548 : Numerics.SpanFeatureBounds (atomOwner ⟨7548,by decide⟩) (atomSpan ⟨7548,by decide⟩) (atomLeft ⟨7548,by decide⟩) (atomRight ⟨7548,by decide⟩) := by
  have hs : atomSpan ⟨7548,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7548,by decide⟩ = (⟨1109199761,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7548,by decide⟩ = (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7548_0_0j0
  · exact n7548_0_0j1
  · exact n7548_0_0j2
  · exact n7548_0_0j3
  · exact n7548_0_0j4
  · exact n7548_0_0j5
  · exact n7548_0_0j6
  · exact n7548_0_0j7
  · exact n7548_0_0j8
  · exact n7548_0_0j9
  · exact n7548_0_0j10
private theorem n7549_0_0j0 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t0
private theorem n7549_0_0j1 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t1
private theorem n7549_0_0j2 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t2
private theorem n7549_0_0j3 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t3
private theorem n7549_0_0j5 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t5
private theorem n7549_0_0j6 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7549_0_0v (fun _ => activeSpan132) n7549_0_0t6
private theorem n7549_0_0j7 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t7
private theorem n7549_0_0j8 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t8
private theorem n7549_0_0j9 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7549_0_0v (by simp) n7549_0_0t9
private theorem n7549_0_0j4 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7549_valid endpointValue7550_valid endpointPass7549_4
private theorem n7549_0_0j10 : SpanFeatureComponent (atomOwner ⟨7549,by decide⟩) 132 (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7549_valid endpointValue7550_valid endpointPass7549_10
theorem atomReplay7549 : Numerics.SpanFeatureBounds (atomOwner ⟨7549,by decide⟩) (atomSpan ⟨7549,by decide⟩) (atomLeft ⟨7549,by decide⟩) (atomRight ⟨7549,by decide⟩) := by
  have hs : atomSpan ⟨7549,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7549,by decide⟩ = (⟨3743596441,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7549,by decide⟩ = (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7549_0_0j0
  · exact n7549_0_0j1
  · exact n7549_0_0j2
  · exact n7549_0_0j3
  · exact n7549_0_0j4
  · exact n7549_0_0j5
  · exact n7549_0_0j6
  · exact n7549_0_0j7
  · exact n7549_0_0j8
  · exact n7549_0_0j9
  · exact n7549_0_0j10
private theorem n7550_0_0j0 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t0
private theorem n7550_0_0j1 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t1
private theorem n7550_0_0j2 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t2
private theorem n7550_0_0j3 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t3
private theorem n7550_0_0j5 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t5
private theorem n7550_0_0j6 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7550_0_0v (fun _ => activeSpan132) n7550_0_0t6
private theorem n7550_0_0j7 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t7
private theorem n7550_0_0j8 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t8
private theorem n7550_0_0j9 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7550_0_0v (by simp) n7550_0_0t9
private theorem n7550_0_0j4 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7550_valid endpointValue7551_valid endpointPass7550_4
private theorem n7550_0_0j10 : SpanFeatureComponent (atomOwner ⟨7550,by decide⟩) 132 (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) (⟨270811,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7550_valid endpointValue7551_valid endpointPass7550_10
theorem atomReplay7550 : Numerics.SpanFeatureBounds (atomOwner ⟨7550,by decide⟩) (atomSpan ⟨7550,by decide⟩) (atomLeft ⟨7550,by decide⟩) (atomRight ⟨7550,by decide⟩) := by
  have hs : atomSpan ⟨7550,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7550,by decide⟩ = (⟨5989830077,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7550,by decide⟩ = (⟨270811,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7550_0_0j0
  · exact n7550_0_0j1
  · exact n7550_0_0j2
  · exact n7550_0_0j3
  · exact n7550_0_0j4
  · exact n7550_0_0j5
  · exact n7550_0_0j6
  · exact n7550_0_0j7
  · exact n7550_0_0j8
  · exact n7550_0_0j9
  · exact n7550_0_0j10
private theorem n7551_0_0j0 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t0
private theorem n7551_0_0j1 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t1
private theorem n7551_0_0j2 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t2
private theorem n7551_0_0j3 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t3
private theorem n7551_0_0j5 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t5
private theorem n7551_0_0j6 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes132) n7551_0_0v (fun _ => activeSpan132) n7551_0_0t6
private theorem n7551_0_0j7 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t7
private theorem n7551_0_0j8 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t8
private theorem n7551_0_0j9 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n7551_0_0v (by simp) n7551_0_0t9
private theorem n7551_0_0j4 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion139.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue7551_valid endpointValue7552_valid endpointPass7551_4
private theorem n7551_0_0j10 : SpanFeatureComponent (atomOwner ⟨7551,by decide⟩) 132 (⟨270811,409600,by decide,by decide⟩ : ℚ) (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion387.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue7551_valid endpointValue7552_valid endpointPass7551_10
theorem atomReplay7551 : Numerics.SpanFeatureBounds (atomOwner ⟨7551,by decide⟩) (atomSpan ⟨7551,by decide⟩) (atomLeft ⟨7551,by decide⟩) (atomRight ⟨7551,by decide⟩) := by
  have hs : atomSpan ⟨7551,by decide⟩ = 132 := by decide +kernel
  have hl : atomLeft ⟨7551,by decide⟩ = (⟨270811,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨7551,by decide⟩ = (⟨29949910703,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n7551_0_0j0
  · exact n7551_0_0j1
  · exact n7551_0_0j2
  · exact n7551_0_0j3
  · exact n7551_0_0j4
  · exact n7551_0_0j5
  · exact n7551_0_0j6
  · exact n7551_0_0j7
  · exact n7551_0_0j8
  · exact n7551_0_0j9
  · exact n7551_0_0j10

theorem replayPart235 : CoversIndices AtomReplayed 7520 7552 := by
  refine coversIndices_of_fin (P := AtomReplayed) 7520 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay7520
  · intro h
    exact atomReplay7521
  · intro h
    exact atomReplay7522
  · intro h
    exact atomReplay7523
  · intro h
    exact atomReplay7524
  · intro h
    exact atomReplay7525
  · intro h
    exact atomReplay7526
  · intro h
    exact atomReplay7527
  · intro h
    exact atomReplay7528
  · intro h
    exact atomReplay7529
  · intro h
    exact atomReplay7530
  · intro h
    exact atomReplay7531
  · intro h
    exact atomReplay7532
  · intro h
    exact atomReplay7533
  · intro h
    exact atomReplay7534
  · intro h
    exact atomReplay7535
  · intro h
    exact atomReplay7536
  · intro h
    exact atomReplay7537
  · intro h
    exact atomReplay7538
  · intro h
    exact atomReplay7539
  · intro h
    exact atomReplay7540
  · intro h
    exact atomReplay7541
  · intro h
    exact atomReplay7542
  · intro h
    exact atomReplay7543
  · intro h
    exact atomReplay7544
  · intro h
    exact atomReplay7545
  · intro h
    exact atomReplay7546
  · intro h
    exact atomReplay7547
  · intro h
    exact atomReplay7548
  · intro h
    exact atomReplay7549
  · intro h
    exact atomReplay7550
  · intro h
    exact atomReplay7551
end Frankl.CertificateFeature
