import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part070
import Frankl.CertificateFeatureReplay.Part068
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2240_0_0j0 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t0
private theorem n2240_0_0j1 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t1
private theorem n2240_0_0j2 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t2
private theorem n2240_0_0j3 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t3
private theorem n2240_0_0j5 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t5
private theorem n2240_0_0j6 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2240_0_0v (fun _ => activeSpan123) n2240_0_0t6
private theorem n2240_0_0j7 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t7
private theorem n2240_0_0j8 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t8
private theorem n2240_0_0j9 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2240_0_0v (by simp) n2240_0_0t9
private theorem n2240_0_0j4 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2240_valid endpointValue2241_valid endpointPass2240_4
private theorem n2240_0_0j10 : SpanFeatureComponent (atomOwner ⟨2240,by decide⟩) 123 (⟨437252777,707788800,by decide,by decide⟩ : ℚ) (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2240_valid endpointValue2241_valid endpointPass2240_10
theorem atomReplay2240 : Numerics.SpanFeatureBounds (atomOwner ⟨2240,by decide⟩) (atomSpan ⟨2240,by decide⟩) (atomLeft ⟨2240,by decide⟩) (atomRight ⟨2240,by decide⟩) := by
  have hs : atomSpan ⟨2240,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2240,by decide⟩ = (⟨437252777,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2240,by decide⟩ = (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2240_0_0j0
  · exact n2240_0_0j1
  · exact n2240_0_0j2
  · exact n2240_0_0j3
  · exact n2240_0_0j4
  · exact n2240_0_0j5
  · exact n2240_0_0j6
  · exact n2240_0_0j7
  · exact n2240_0_0j8
  · exact n2240_0_0j9
  · exact n2240_0_0j10
private theorem n2241_0_0j0 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t0
private theorem n2241_0_0j1 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t1
private theorem n2241_0_0j2 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t2
private theorem n2241_0_0j3 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t3
private theorem n2241_0_0j5 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t5
private theorem n2241_0_0j6 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2241_0_0v (fun _ => activeSpan123) n2241_0_0t6
private theorem n2241_0_0j7 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t7
private theorem n2241_0_0j8 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t8
private theorem n2241_0_0j9 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2241_0_0v (by simp) n2241_0_0t9
private theorem n2241_0_0j4 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2241_valid endpointValue2242_valid endpointPass2241_4
private theorem n2241_0_0j10 : SpanFeatureComponent (atomOwner ⟨2241,by decide⟩) 123 (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) (⟨129560451,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2241_valid endpointValue2242_valid endpointPass2241_10
theorem atomReplay2241 : Numerics.SpanFeatureBounds (atomOwner ⟨2241,by decide⟩) (atomSpan ⟨2241,by decide⟩) (atomLeft ⟨2241,by decide⟩) (atomRight ⟨2241,by decide⟩) := by
  have hs : atomSpan ⟨2241,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2241,by decide⟩ = (⟨27984617659,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2241,by decide⟩ = (⟨129560451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2241_0_0j0
  · exact n2241_0_0j1
  · exact n2241_0_0j2
  · exact n2241_0_0j3
  · exact n2241_0_0j4
  · exact n2241_0_0j5
  · exact n2241_0_0j6
  · exact n2241_0_0j7
  · exact n2241_0_0j8
  · exact n2241_0_0j9
  · exact n2241_0_0j10
private theorem n2242_0_0j0 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t0
private theorem n2242_0_0j1 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t1
private theorem n2242_0_0j2 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t2
private theorem n2242_0_0j3 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t3
private theorem n2242_0_0j5 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t5
private theorem n2242_0_0j6 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2242_0_0v (fun _ => activeSpan123) n2242_0_0t6
private theorem n2242_0_0j7 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t7
private theorem n2242_0_0j8 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t8
private theorem n2242_0_0j9 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2242_0_0v (by simp) n2242_0_0t9
private theorem n2242_0_0j4 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2242_valid endpointValue2243_valid endpointPass2242_4
private theorem n2242_0_0j10 : SpanFeatureComponent (atomOwner ⟨2242,by decide⟩) 123 (⟨129560451,209715200,by decide,by decide⟩ : ℚ) (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2242_valid endpointValue2243_valid endpointPass2242_10
theorem atomReplay2242 : Numerics.SpanFeatureBounds (atomOwner ⟨2242,by decide⟩) (atomSpan ⟨2242,by decide⟩) (atomLeft ⟨2242,by decide⟩) (atomRight ⟨2242,by decide⟩) := by
  have hs : atomSpan ⟨2242,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2242,by decide⟩ = (⟨129560451,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2242,by decide⟩ = (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2242_0_0j0
  · exact n2242_0_0j1
  · exact n2242_0_0j2
  · exact n2242_0_0j3
  · exact n2242_0_0j4
  · exact n2242_0_0j5
  · exact n2242_0_0j6
  · exact n2242_0_0j7
  · exact n2242_0_0j8
  · exact n2242_0_0j9
  · exact n2242_0_0j10
private theorem n2243_0_0j0 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t0
private theorem n2243_0_0j1 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t1
private theorem n2243_0_0j2 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t2
private theorem n2243_0_0j3 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t3
private theorem n2243_0_0j5 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t5
private theorem n2243_0_0j6 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2243_0_0v (fun _ => activeSpan123) n2243_0_0t6
private theorem n2243_0_0j7 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t7
private theorem n2243_0_0j8 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t8
private theorem n2243_0_0j9 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2243_0_0v (by simp) n2243_0_0t9
private theorem n2243_0_0j4 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2243_valid endpointValue2244_valid endpointPass2243_4
private theorem n2243_0_0j10 : SpanFeatureComponent (atomOwner ⟨2243,by decide⟩) 123 (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) (⟨854063,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2243_valid endpointValue2244_valid endpointPass2243_10
theorem atomReplay2243 : Numerics.SpanFeatureBounds (atomOwner ⟨2243,by decide⟩) (atomSpan ⟨2243,by decide⟩) (atomLeft ⟨2243,by decide⟩) (atomRight ⟨2243,by decide⟩) := by
  have hs : atomSpan ⟨2243,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2243,by decide⟩ = (⟨27985496993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2243,by decide⟩ = (⟨854063,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2243_0_0j0
  · exact n2243_0_0j1
  · exact n2243_0_0j2
  · exact n2243_0_0j3
  · exact n2243_0_0j4
  · exact n2243_0_0j5
  · exact n2243_0_0j6
  · exact n2243_0_0j7
  · exact n2243_0_0j8
  · exact n2243_0_0j9
  · exact n2243_0_0j10
private theorem n2244_0_0j0 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t0
private theorem n2244_0_0j1 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t1
private theorem n2244_0_0j2 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t2
private theorem n2244_0_0j3 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t3
private theorem n2244_0_0j5 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t5
private theorem n2244_0_0j6 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2244_0_0v (fun _ => activeSpan123) n2244_0_0t6
private theorem n2244_0_0j7 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t7
private theorem n2244_0_0j8 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t8
private theorem n2244_0_0j9 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2244_0_0v (by simp) n2244_0_0t9
private theorem n2244_0_0j4 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2244_valid endpointValue2245_valid endpointPass2244_4
private theorem n2244_0_0j10 : SpanFeatureComponent (atomOwner ⟨2244,by decide⟩) 123 (⟨854063,1382400,by decide,by decide⟩ : ℚ) (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2244_valid endpointValue2245_valid endpointPass2244_10
theorem atomReplay2244 : Numerics.SpanFeatureBounds (atomOwner ⟨2244,by decide⟩) (atomSpan ⟨2244,by decide⟩) (atomLeft ⟨2244,by decide⟩) (atomRight ⟨2244,by decide⟩) := by
  have hs : atomSpan ⟨2244,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2244,by decide⟩ = (⟨854063,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2244,by decide⟩ = (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2244_0_0j0
  · exact n2244_0_0j1
  · exact n2244_0_0j2
  · exact n2244_0_0j3
  · exact n2244_0_0j4
  · exact n2244_0_0j5
  · exact n2244_0_0j6
  · exact n2244_0_0j7
  · exact n2244_0_0j8
  · exact n2244_0_0j9
  · exact n2244_0_0j10
private theorem n2245_0_0j0 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t0
private theorem n2245_0_0j1 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t1
private theorem n2245_0_0j2 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t2
private theorem n2245_0_0j3 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t3
private theorem n2245_0_0j5 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t5
private theorem n2245_0_0j6 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2245_0_0v (fun _ => activeSpan123) n2245_0_0t6
private theorem n2245_0_0j7 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t7
private theorem n2245_0_0j8 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t8
private theorem n2245_0_0j9 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2245_0_0v (by simp) n2245_0_0t9
private theorem n2245_0_0j4 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2245_valid endpointValue2246_valid endpointPass2245_4
private theorem n2245_0_0j10 : SpanFeatureComponent (atomOwner ⟨2245,by decide⟩) 123 (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2245_valid endpointValue2246_valid endpointPass2245_10
theorem atomReplay2245 : Numerics.SpanFeatureBounds (atomOwner ⟨2245,by decide⟩) (atomSpan ⟨2245,by decide⟩) (atomLeft ⟨2245,by decide⟩) (atomRight ⟨2245,by decide⟩) := by
  have hs : atomSpan ⟨2245,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2245,by decide⟩ = (⟨1036532429,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2245,by decide⟩ = (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2245_0_0j0
  · exact n2245_0_0j1
  · exact n2245_0_0j2
  · exact n2245_0_0j3
  · exact n2245_0_0j4
  · exact n2245_0_0j5
  · exact n2245_0_0j6
  · exact n2245_0_0j7
  · exact n2245_0_0j8
  · exact n2245_0_0j9
  · exact n2245_0_0j10
private theorem n2246_0_0j0 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t0
private theorem n2246_0_0j1 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t1
private theorem n2246_0_0j2 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t2
private theorem n2246_0_0j3 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t3
private theorem n2246_0_0j5 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t5
private theorem n2246_0_0j6 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2246_0_0v (fun _ => activeSpan123) n2246_0_0t6
private theorem n2246_0_0j7 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t7
private theorem n2246_0_0j8 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t8
private theorem n2246_0_0j9 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2246_0_0v (by simp) n2246_0_0t9
private theorem n2246_0_0j4 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2246_valid endpointValue2247_valid endpointPass2246_4
private theorem n2246_0_0j10 : SpanFeatureComponent (atomOwner ⟨2246,by decide⟩) 123 (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2246_valid endpointValue2247_valid endpointPass2246_10
theorem atomReplay2246 : Numerics.SpanFeatureBounds (atomOwner ⟨2246,by decide⟩) (atomSpan ⟨2246,by decide⟩) (atomLeft ⟨2246,by decide⟩) (atomRight ⟨2246,by decide⟩) := by
  have hs : atomSpan ⟨2246,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2246,by decide⟩ = (⟨3498351823,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2246,by decide⟩ = (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2246_0_0j0
  · exact n2246_0_0j1
  · exact n2246_0_0j2
  · exact n2246_0_0j3
  · exact n2246_0_0j4
  · exact n2246_0_0j5
  · exact n2246_0_0j6
  · exact n2246_0_0j7
  · exact n2246_0_0j8
  · exact n2246_0_0j9
  · exact n2246_0_0j10
private theorem n2247_0_0j0 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t0
private theorem n2247_0_0j1 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t1
private theorem n2247_0_0j2 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t2
private theorem n2247_0_0j3 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t3
private theorem n2247_0_0j5 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t5
private theorem n2247_0_0j6 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2247_0_0v (fun _ => activeSpan123) n2247_0_0t6
private theorem n2247_0_0j7 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t7
private theorem n2247_0_0j8 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t8
private theorem n2247_0_0j9 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2247_0_0v (by simp) n2247_0_0t9
private theorem n2247_0_0j4 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2247_valid endpointValue2248_valid endpointPass2247_4
private theorem n2247_0_0j10 : SpanFeatureComponent (atomOwner ⟨2247,by decide⟩) 123 (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) (⟨16196581,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2247_valid endpointValue2248_valid endpointPass2247_10
theorem atomReplay2247 : Numerics.SpanFeatureBounds (atomOwner ⟨2247,by decide⟩) (atomSpan ⟨2247,by decide⟩) (atomLeft ⟨2247,by decide⟩) (atomRight ⟨2247,by decide⟩) := by
  have hs : atomSpan ⟨2247,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2247,by decide⟩ = (⟨27987253381,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2247,by decide⟩ = (⟨16196581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2247_0_0j0
  · exact n2247_0_0j1
  · exact n2247_0_0j2
  · exact n2247_0_0j3
  · exact n2247_0_0j4
  · exact n2247_0_0j5
  · exact n2247_0_0j6
  · exact n2247_0_0j7
  · exact n2247_0_0j8
  · exact n2247_0_0j9
  · exact n2247_0_0j10
private theorem n2248_0_0j0 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t0
private theorem n2248_0_0j1 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t1
private theorem n2248_0_0j2 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t2
private theorem n2248_0_0j3 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t3
private theorem n2248_0_0j5 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t5
private theorem n2248_0_0j6 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2248_0_0v (fun _ => activeSpan123) n2248_0_0t6
private theorem n2248_0_0j7 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t7
private theorem n2248_0_0j8 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t8
private theorem n2248_0_0j9 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2248_0_0v (by simp) n2248_0_0t9
private theorem n2248_0_0j4 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2248_valid endpointValue2249_valid endpointPass2248_4
private theorem n2248_0_0j10 : SpanFeatureComponent (atomOwner ⟨2248,by decide⟩) 123 (⟨16196581,26214400,by decide,by decide⟩ : ℚ) (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2248_valid endpointValue2249_valid endpointPass2248_10
theorem atomReplay2248 : Numerics.SpanFeatureBounds (atomOwner ⟨2248,by decide⟩) (atomSpan ⟨2248,by decide⟩) (atomLeft ⟨2248,by decide⟩) (atomRight ⟨2248,by decide⟩) := by
  have hs : atomSpan ⟨2248,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2248,by decide⟩ = (⟨16196581,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2248,by decide⟩ = (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2248_0_0j0
  · exact n2248_0_0j1
  · exact n2248_0_0j2
  · exact n2248_0_0j3
  · exact n2248_0_0j4
  · exact n2248_0_0j5
  · exact n2248_0_0j6
  · exact n2248_0_0j7
  · exact n2248_0_0j8
  · exact n2248_0_0j9
  · exact n2248_0_0j10
private theorem n2249_0_0j0 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t0
private theorem n2249_0_0j1 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t1
private theorem n2249_0_0j2 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t2
private theorem n2249_0_0j3 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t3
private theorem n2249_0_0j5 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t5
private theorem n2249_0_0j6 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2249_0_0v (fun _ => activeSpan123) n2249_0_0t6
private theorem n2249_0_0j7 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t7
private theorem n2249_0_0j8 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t8
private theorem n2249_0_0j9 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2249_0_0v (by simp) n2249_0_0t9
private theorem n2249_0_0j4 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2249_valid endpointValue2250_valid endpointPass2249_4
private theorem n2249_0_0j10 : SpanFeatureComponent (atomOwner ⟨2249,by decide⟩) 123 (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2249_valid endpointValue2250_valid endpointPass2249_10
theorem atomReplay2249 : Numerics.SpanFeatureBounds (atomOwner ⟨2249,by decide⟩) (atomSpan ⟨2249,by decide⟩) (atomLeft ⟨2249,by decide⟩) (atomRight ⟨2249,by decide⟩) := by
  have hs : atomSpan ⟨2249,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2249,by decide⟩ = (⟨27988130339,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2249,by decide⟩ = (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2249_0_0j0
  · exact n2249_0_0j1
  · exact n2249_0_0j2
  · exact n2249_0_0j3
  · exact n2249_0_0j4
  · exact n2249_0_0j5
  · exact n2249_0_0j6
  · exact n2249_0_0j7
  · exact n2249_0_0j8
  · exact n2249_0_0j9
  · exact n2249_0_0j10
private theorem n2250_0_0j0 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t0
private theorem n2250_0_0j1 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t1
private theorem n2250_0_0j2 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t2
private theorem n2250_0_0j3 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t3
private theorem n2250_0_0j5 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t5
private theorem n2250_0_0j6 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2250_0_0v (fun _ => activeSpan123) n2250_0_0t6
private theorem n2250_0_0j7 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t7
private theorem n2250_0_0j8 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t8
private theorem n2250_0_0j9 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2250_0_0v (by simp) n2250_0_0t9
private theorem n2250_0_0j4 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2250_valid endpointValue2251_valid endpointPass2250_4
private theorem n2250_0_0j10 : SpanFeatureComponent (atomOwner ⟨2250,by decide⟩) 123 (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2250_valid endpointValue2251_valid endpointPass2250_10
theorem atomReplay2250 : Numerics.SpanFeatureBounds (atomOwner ⟨2250,by decide⟩) (atomSpan ⟨2250,by decide⟩) (atomLeft ⟨2250,by decide⟩) (atomRight ⟨2250,by decide⟩) := by
  have hs : atomSpan ⟨2250,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2250,by decide⟩ = (⟨3498571061,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2250,by decide⟩ = (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2250_0_0j0
  · exact n2250_0_0j1
  · exact n2250_0_0j2
  · exact n2250_0_0j3
  · exact n2250_0_0j4
  · exact n2250_0_0j5
  · exact n2250_0_0j6
  · exact n2250_0_0j7
  · exact n2250_0_0j8
  · exact n2250_0_0j9
  · exact n2250_0_0j10
private theorem n2251_0_0j0 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t0
private theorem n2251_0_0j1 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t1
private theorem n2251_0_0j2 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t2
private theorem n2251_0_0j3 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t3
private theorem n2251_0_0j5 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t5
private theorem n2251_0_0j6 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2251_0_0v (fun _ => activeSpan123) n2251_0_0t6
private theorem n2251_0_0j7 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t7
private theorem n2251_0_0j8 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t8
private theorem n2251_0_0j9 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2251_0_0v (by simp) n2251_0_0t9
private theorem n2251_0_0j4 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2251_valid endpointValue2252_valid endpointPass2251_4
private theorem n2251_0_0j10 : SpanFeatureComponent (atomOwner ⟨2251,by decide⟩) 123 (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) (⟨54666883,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2251_valid endpointValue2252_valid endpointPass2251_10
theorem atomReplay2251 : Numerics.SpanFeatureBounds (atomOwner ⟨2251,by decide⟩) (atomSpan ⟨2251,by decide⟩) (atomLeft ⟨2251,by decide⟩) (atomRight ⟨2251,by decide⟩) := by
  have hs : atomSpan ⟨2251,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2251,by decide⟩ = (⟨1036629867,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2251,by decide⟩ = (⟨54666883,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2251_0_0j0
  · exact n2251_0_0j1
  · exact n2251_0_0j2
  · exact n2251_0_0j3
  · exact n2251_0_0j4
  · exact n2251_0_0j5
  · exact n2251_0_0j6
  · exact n2251_0_0j7
  · exact n2251_0_0j8
  · exact n2251_0_0j9
  · exact n2251_0_0j10
private theorem n2252_0_0j0 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t0
private theorem n2252_0_0j1 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t1
private theorem n2252_0_0j2 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t2
private theorem n2252_0_0j3 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t3
private theorem n2252_0_0j5 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t5
private theorem n2252_0_0j6 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2252_0_0v (fun _ => activeSpan123) n2252_0_0t6
private theorem n2252_0_0j7 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t7
private theorem n2252_0_0j8 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t8
private theorem n2252_0_0j9 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2252_0_0v (by simp) n2252_0_0t9
private theorem n2252_0_0j4 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2252_valid endpointValue2253_valid endpointPass2252_4
private theorem n2252_0_0j10 : SpanFeatureComponent (atomOwner ⟨2252,by decide⟩) 123 (⟨54666883,88473600,by decide,by decide⟩ : ℚ) (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2252_valid endpointValue2253_valid endpointPass2252_10
theorem atomReplay2252 : Numerics.SpanFeatureBounds (atomOwner ⟨2252,by decide⟩) (atomSpan ⟨2252,by decide⟩) (atomLeft ⟨2252,by decide⟩) (atomRight ⟨2252,by decide⟩) := by
  have hs : atomSpan ⟨2252,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2252,by decide⟩ = (⟨54666883,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2252,by decide⟩ = (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2252_0_0j0
  · exact n2252_0_0j1
  · exact n2252_0_0j2
  · exact n2252_0_0j3
  · exact n2252_0_0j4
  · exact n2252_0_0j5
  · exact n2252_0_0j6
  · exact n2252_0_0j7
  · exact n2252_0_0j8
  · exact n2252_0_0j9
  · exact n2252_0_0j10
private theorem n2253_0_0j0 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t0
private theorem n2253_0_0j1 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t1
private theorem n2253_0_0j2 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t2
private theorem n2253_0_0j3 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t3
private theorem n2253_0_0j5 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t5
private theorem n2253_0_0j6 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2253_0_0v (fun _ => activeSpan123) n2253_0_0t6
private theorem n2253_0_0j7 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t7
private theorem n2253_0_0j8 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t8
private theorem n2253_0_0j9 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2253_0_0v (by simp) n2253_0_0t9
private theorem n2253_0_0j4 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2253_valid endpointValue2254_valid endpointPass2253_4
private theorem n2253_0_0j10 : SpanFeatureComponent (atomOwner ⟨2253,by decide⟩) 123 (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) (⟨129584809,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2253_valid endpointValue2254_valid endpointPass2253_10
theorem atomReplay2253 : Numerics.SpanFeatureBounds (atomOwner ⟨2253,by decide⟩) (atomSpan ⟨2253,by decide⟩) (atomLeft ⟨2253,by decide⟩) (atomRight ⟨2253,by decide⟩) := by
  have hs : atomSpan ⟨2253,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2253,by decide⟩ = (⟨27989881543,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2253,by decide⟩ = (⟨129584809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2253_0_0j0
  · exact n2253_0_0j1
  · exact n2253_0_0j2
  · exact n2253_0_0j3
  · exact n2253_0_0j4
  · exact n2253_0_0j5
  · exact n2253_0_0j6
  · exact n2253_0_0j7
  · exact n2253_0_0j8
  · exact n2253_0_0j9
  · exact n2253_0_0j10
private theorem n2254_0_0j0 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t0
private theorem n2254_0_0j1 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t1
private theorem n2254_0_0j2 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t2
private theorem n2254_0_0j3 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t3
private theorem n2254_0_0j5 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t5
private theorem n2254_0_0j6 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2254_0_0v (fun _ => activeSpan123) n2254_0_0t6
private theorem n2254_0_0j7 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t7
private theorem n2254_0_0j8 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t8
private theorem n2254_0_0j9 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2254_0_0v (by simp) n2254_0_0t9
private theorem n2254_0_0j4 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2254_valid endpointValue2255_valid endpointPass2254_4
private theorem n2254_0_0j10 : SpanFeatureComponent (atomOwner ⟨2254,by decide⟩) 123 (⟨129584809,209715200,by decide,by decide⟩ : ℚ) (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2254_valid endpointValue2255_valid endpointPass2254_10
theorem atomReplay2254 : Numerics.SpanFeatureBounds (atomOwner ⟨2254,by decide⟩) (atomSpan ⟨2254,by decide⟩) (atomLeft ⟨2254,by decide⟩) (atomRight ⟨2254,by decide⟩) := by
  have hs : atomSpan ⟨2254,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2254,by decide⟩ = (⟨129584809,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2254,by decide⟩ = (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2254_0_0j0
  · exact n2254_0_0j1
  · exact n2254_0_0j2
  · exact n2254_0_0j3
  · exact n2254_0_0j4
  · exact n2254_0_0j5
  · exact n2254_0_0j6
  · exact n2254_0_0j7
  · exact n2254_0_0j8
  · exact n2254_0_0j9
  · exact n2254_0_0j10
private theorem n2255_0_0j0 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t0
private theorem n2255_0_0j1 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t1
private theorem n2255_0_0j2 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t2
private theorem n2255_0_0j3 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t3
private theorem n2255_0_0j5 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t5
private theorem n2255_0_0j6 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2255_0_0v (fun _ => activeSpan123) n2255_0_0t6
private theorem n2255_0_0j7 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t7
private theorem n2255_0_0j8 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t8
private theorem n2255_0_0j9 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2255_0_0v (by simp) n2255_0_0t9
private theorem n2255_0_0j4 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2255_valid endpointValue2256_valid endpointPass2255_4
private theorem n2255_0_0j10 : SpanFeatureComponent (atomOwner ⟨2255,by decide⟩) 123 (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) (⟨437362381,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2255_valid endpointValue2256_valid endpointPass2255_10
theorem atomReplay2255 : Numerics.SpanFeatureBounds (atomOwner ⟨2255,by decide⟩) (atomSpan ⟨2255,by decide⟩) (atomLeft ⟨2255,by decide⟩) (atomRight ⟨2255,by decide⟩) := by
  have hs : atomSpan ⟨2255,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2255,by decide⟩ = (⟨27990755693,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2255,by decide⟩ = (⟨437362381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2255_0_0j0
  · exact n2255_0_0j1
  · exact n2255_0_0j2
  · exact n2255_0_0j3
  · exact n2255_0_0j4
  · exact n2255_0_0j5
  · exact n2255_0_0j6
  · exact n2255_0_0j7
  · exact n2255_0_0j8
  · exact n2255_0_0j9
  · exact n2255_0_0j10
private theorem n2256_0_0j0 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t0
private theorem n2256_0_0j1 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t1
private theorem n2256_0_0j2 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t2
private theorem n2256_0_0j3 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t3
private theorem n2256_0_0j5 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t5
private theorem n2256_0_0j6 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2256_0_0v (fun _ => activeSpan123) n2256_0_0t6
private theorem n2256_0_0j7 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t7
private theorem n2256_0_0j8 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t8
private theorem n2256_0_0j9 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2256_0_0v (by simp) n2256_0_0t9
private theorem n2256_0_0j4 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2256_valid endpointValue2257_valid endpointPass2256_4
private theorem n2256_0_0j10 : SpanFeatureComponent (atomOwner ⟨2256,by decide⟩) 123 (⟨437362381,707788800,by decide,by decide⟩ : ℚ) (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2256_valid endpointValue2257_valid endpointPass2256_10
theorem atomReplay2256 : Numerics.SpanFeatureBounds (atomOwner ⟨2256,by decide⟩) (atomSpan ⟨2256,by decide⟩) (atomLeft ⟨2256,by decide⟩) (atomRight ⟨2256,by decide⟩) := by
  have hs : atomSpan ⟨2256,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2256,by decide⟩ = (⟨437362381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2256,by decide⟩ = (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2256_0_0j0
  · exact n2256_0_0j1
  · exact n2256_0_0j2
  · exact n2256_0_0j3
  · exact n2256_0_0j4
  · exact n2256_0_0j5
  · exact n2256_0_0j6
  · exact n2256_0_0j7
  · exact n2256_0_0j8
  · exact n2256_0_0j9
  · exact n2256_0_0j10
private theorem n2257_0_0j0 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t0
private theorem n2257_0_0j1 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t1
private theorem n2257_0_0j2 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t2
private theorem n2257_0_0j3 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t3
private theorem n2257_0_0j5 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t5
private theorem n2257_0_0j6 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2257_0_0v (fun _ => activeSpan123) n2257_0_0t6
private theorem n2257_0_0j7 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t7
private theorem n2257_0_0j8 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t8
private theorem n2257_0_0j9 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2257_0_0v (by simp) n2257_0_0t9
private theorem n2257_0_0j4 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2257_valid endpointValue2258_valid endpointPass2257_4
private theorem n2257_0_0j10 : SpanFeatureComponent (atomOwner ⟨2257,by decide⟩) 123 (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2257_valid endpointValue2258_valid endpointPass2257_10
theorem atomReplay2257 : Numerics.SpanFeatureBounds (atomOwner ⟨2257,by decide⟩) (atomSpan ⟨2257,by decide⟩) (atomLeft ⟨2257,by decide⟩) (atomRight ⟨2257,by decide⟩) := by
  have hs : atomSpan ⟨2257,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2257,by decide⟩ = (⟨1036726993,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2257,by decide⟩ = (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2257_0_0j0
  · exact n2257_0_0j1
  · exact n2257_0_0j2
  · exact n2257_0_0j3
  · exact n2257_0_0j4
  · exact n2257_0_0j5
  · exact n2257_0_0j6
  · exact n2257_0_0j7
  · exact n2257_0_0j8
  · exact n2257_0_0j9
  · exact n2257_0_0j10
private theorem n2258_0_0j0 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t0
private theorem n2258_0_0j1 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t1
private theorem n2258_0_0j2 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t2
private theorem n2258_0_0j3 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t3
private theorem n2258_0_0j5 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t5
private theorem n2258_0_0j6 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2258_0_0v (fun _ => activeSpan123) n2258_0_0t6
private theorem n2258_0_0j7 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t7
private theorem n2258_0_0j8 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t8
private theorem n2258_0_0j9 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2258_0_0v (by simp) n2258_0_0t9
private theorem n2258_0_0j4 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2258_valid endpointValue2259_valid endpointPass2258_4
private theorem n2258_0_0j10 : SpanFeatureComponent (atomOwner ⟨2258,by decide⟩) 123 (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2258_valid endpointValue2259_valid endpointPass2258_10
theorem atomReplay2258 : Numerics.SpanFeatureBounds (atomOwner ⟨2258,by decide⟩) (atomSpan ⟨2258,by decide⟩) (atomLeft ⟨2258,by decide⟩) (atomRight ⟨2258,by decide⟩) := by
  have hs : atomSpan ⟨2258,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2258,by decide⟩ = (⟨3499008121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2258,by decide⟩ = (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2258_0_0j0
  · exact n2258_0_0j1
  · exact n2258_0_0j2
  · exact n2258_0_0j3
  · exact n2258_0_0j4
  · exact n2258_0_0j5
  · exact n2258_0_0j6
  · exact n2258_0_0j7
  · exact n2258_0_0j8
  · exact n2258_0_0j9
  · exact n2258_0_0j10
private theorem n2259_0_0j0 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t0
private theorem n2259_0_0j1 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t1
private theorem n2259_0_0j2 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t2
private theorem n2259_0_0j3 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t3
private theorem n2259_0_0j5 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t5
private theorem n2259_0_0j6 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2259_0_0v (fun _ => activeSpan123) n2259_0_0t6
private theorem n2259_0_0j7 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t7
private theorem n2259_0_0j8 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t8
private theorem n2259_0_0j9 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2259_0_0v (by simp) n2259_0_0t9
private theorem n2259_0_0j4 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2259_valid endpointValue2260_valid endpointPass2259_4
private theorem n2259_0_0j10 : SpanFeatureComponent (atomOwner ⟨2259,by decide⟩) 123 (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) (⟨253119,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2259_valid endpointValue2260_valid endpointPass2259_10
theorem atomReplay2259 : Numerics.SpanFeatureBounds (atomOwner ⟨2259,by decide⟩) (atomSpan ⟨2259,by decide⟩) (atomLeft ⟨2259,by decide⟩) (atomRight ⟨2259,by decide⟩) := by
  have hs : atomSpan ⟨2259,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2259,by decide⟩ = (⟨27992500849,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2259,by decide⟩ = (⟨253119,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2259_0_0j0
  · exact n2259_0_0j1
  · exact n2259_0_0j2
  · exact n2259_0_0j3
  · exact n2259_0_0j4
  · exact n2259_0_0j5
  · exact n2259_0_0j6
  · exact n2259_0_0j7
  · exact n2259_0_0j8
  · exact n2259_0_0j9
  · exact n2259_0_0j10
private theorem n2260_0_0j0 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t0
private theorem n2260_0_0j1 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t1
private theorem n2260_0_0j2 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t2
private theorem n2260_0_0j3 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t3
private theorem n2260_0_0j5 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t5
private theorem n2260_0_0j6 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2260_0_0v (fun _ => activeSpan123) n2260_0_0t6
private theorem n2260_0_0j7 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t7
private theorem n2260_0_0j8 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t8
private theorem n2260_0_0j9 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2260_0_0v (by simp) n2260_0_0t9
private theorem n2260_0_0j4 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2260_valid endpointValue2261_valid endpointPass2260_4
private theorem n2260_0_0j10 : SpanFeatureComponent (atomOwner ⟨2260,by decide⟩) 123 (⟨253119,409600,by decide,by decide⟩ : ℚ) (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2260_valid endpointValue2261_valid endpointPass2260_10
theorem atomReplay2260 : Numerics.SpanFeatureBounds (atomOwner ⟨2260,by decide⟩) (atomSpan ⟨2260,by decide⟩) (atomLeft ⟨2260,by decide⟩) (atomRight ⟨2260,by decide⟩) := by
  have hs : atomSpan ⟨2260,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2260,by decide⟩ = (⟨253119,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2260,by decide⟩ = (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2260_0_0j0
  · exact n2260_0_0j1
  · exact n2260_0_0j2
  · exact n2260_0_0j3
  · exact n2260_0_0j4
  · exact n2260_0_0j5
  · exact n2260_0_0j6
  · exact n2260_0_0j7
  · exact n2260_0_0j8
  · exact n2260_0_0j9
  · exact n2260_0_0j10
private theorem n2261_0_0j0 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t0
private theorem n2261_0_0j1 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t1
private theorem n2261_0_0j2 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t2
private theorem n2261_0_0j3 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t3
private theorem n2261_0_0j5 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t5
private theorem n2261_0_0j6 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2261_0_0v (fun _ => activeSpan123) n2261_0_0t6
private theorem n2261_0_0j7 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t7
private theorem n2261_0_0j8 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t8
private theorem n2261_0_0j9 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2261_0_0v (by simp) n2261_0_0t9
private theorem n2261_0_0j4 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2261_valid endpointValue2262_valid endpointPass2261_4
private theorem n2261_0_0j10 : SpanFeatureComponent (atomOwner ⟨2261,by decide⟩) 123 (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2261_valid endpointValue2262_valid endpointPass2261_10
theorem atomReplay2261 : Numerics.SpanFeatureBounds (atomOwner ⟨2261,by decide⟩) (atomSpan ⟨2261,by decide⟩) (atomLeft ⟨2261,by decide⟩) (atomRight ⟨2261,by decide⟩) := by
  have hs : atomSpan ⟨2261,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2261,by decide⟩ = (⟨27993371759,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2261,by decide⟩ = (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2261_0_0j0
  · exact n2261_0_0j1
  · exact n2261_0_0j2
  · exact n2261_0_0j3
  · exact n2261_0_0j4
  · exact n2261_0_0j5
  · exact n2261_0_0j6
  · exact n2261_0_0j7
  · exact n2261_0_0j8
  · exact n2261_0_0j9
  · exact n2261_0_0j10
private theorem n2262_0_0j0 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t0
private theorem n2262_0_0j1 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t1
private theorem n2262_0_0j2 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t2
private theorem n2262_0_0j3 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t3
private theorem n2262_0_0j5 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t5
private theorem n2262_0_0j6 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2262_0_0v (fun _ => activeSpan123) n2262_0_0t6
private theorem n2262_0_0j7 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t7
private theorem n2262_0_0j8 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t8
private theorem n2262_0_0j9 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2262_0_0v (by simp) n2262_0_0t9
private theorem n2262_0_0j4 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2262_valid endpointValue2263_valid endpointPass2262_4
private theorem n2262_0_0j10 : SpanFeatureComponent (atomOwner ⟨2262,by decide⟩) 123 (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2262_valid endpointValue2263_valid endpointPass2262_10
theorem atomReplay2262 : Numerics.SpanFeatureBounds (atomOwner ⟨2262,by decide⟩) (atomSpan ⟨2262,by decide⟩) (atomLeft ⟨2262,by decide⟩) (atomRight ⟨2262,by decide⟩) := by
  have hs : atomSpan ⟨2262,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2262,by decide⟩ = (⟨3499225847,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2262,by decide⟩ = (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2262_0_0j0
  · exact n2262_0_0j1
  · exact n2262_0_0j2
  · exact n2262_0_0j3
  · exact n2262_0_0j4
  · exact n2262_0_0j5
  · exact n2262_0_0j6
  · exact n2262_0_0j7
  · exact n2262_0_0j8
  · exact n2262_0_0j9
  · exact n2262_0_0j10
private theorem n2263_0_0j0 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t0
private theorem n2263_0_0j1 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t1
private theorem n2263_0_0j2 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t2
private theorem n2263_0_0j3 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t3
private theorem n2263_0_0j5 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t5
private theorem n2263_0_0j6 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2263_0_0v (fun _ => activeSpan123) n2263_0_0t6
private theorem n2263_0_0j7 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t7
private theorem n2263_0_0j8 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t8
private theorem n2263_0_0j9 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2263_0_0v (by simp) n2263_0_0t9
private theorem n2263_0_0j4 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2263_valid endpointValue2264_valid endpointPass2263_4
private theorem n2263_0_0j10 : SpanFeatureComponent (atomOwner ⟨2263,by decide⟩) 123 (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) (⟨437416811,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2263_valid endpointValue2264_valid endpointPass2263_10
theorem atomReplay2263 : Numerics.SpanFeatureBounds (atomOwner ⟨2263,by decide⟩) (atomSpan ⟨2263,by decide⟩) (atomLeft ⟨2263,by decide⟩) (atomRight ⟨2263,by decide⟩) := by
  have hs : atomSpan ⟨2263,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2263,by decide⟩ = (⟨1036823759,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2263,by decide⟩ = (⟨437416811,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2263_0_0j0
  · exact n2263_0_0j1
  · exact n2263_0_0j2
  · exact n2263_0_0j3
  · exact n2263_0_0j4
  · exact n2263_0_0j5
  · exact n2263_0_0j6
  · exact n2263_0_0j7
  · exact n2263_0_0j8
  · exact n2263_0_0j9
  · exact n2263_0_0j10
private theorem n2264_0_0j0 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t0
private theorem n2264_0_0j1 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t1
private theorem n2264_0_0j2 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t2
private theorem n2264_0_0j3 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t3
private theorem n2264_0_0j5 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t5
private theorem n2264_0_0j6 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2264_0_0v (fun _ => activeSpan123) n2264_0_0t6
private theorem n2264_0_0j7 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t7
private theorem n2264_0_0j8 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t8
private theorem n2264_0_0j9 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2264_0_0v (by simp) n2264_0_0t9
private theorem n2264_0_0j4 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2264_valid endpointValue2265_valid endpointPass2264_4
private theorem n2264_0_0j10 : SpanFeatureComponent (atomOwner ⟨2264,by decide⟩) 123 (⟨437416811,707788800,by decide,by decide⟩ : ℚ) (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2264_valid endpointValue2265_valid endpointPass2264_10
theorem atomReplay2264 : Numerics.SpanFeatureBounds (atomOwner ⟨2264,by decide⟩) (atomSpan ⟨2264,by decide⟩) (atomLeft ⟨2264,by decide⟩) (atomRight ⟨2264,by decide⟩) := by
  have hs : atomSpan ⟨2264,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2264,by decide⟩ = (⟨437416811,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2264,by decide⟩ = (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2264_0_0j0
  · exact n2264_0_0j1
  · exact n2264_0_0j2
  · exact n2264_0_0j3
  · exact n2264_0_0j4
  · exact n2264_0_0j5
  · exact n2264_0_0j6
  · exact n2264_0_0j7
  · exact n2264_0_0j8
  · exact n2264_0_0j9
  · exact n2264_0_0j10
private theorem n2265_0_0j0 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t0
private theorem n2265_0_0j1 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t1
private theorem n2265_0_0j2 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t2
private theorem n2265_0_0j3 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t3
private theorem n2265_0_0j5 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t5
private theorem n2265_0_0j6 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2265_0_0v (fun _ => activeSpan123) n2265_0_0t6
private theorem n2265_0_0j7 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t7
private theorem n2265_0_0j8 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t8
private theorem n2265_0_0j9 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2265_0_0v (by simp) n2265_0_0t9
private theorem n2265_0_0j4 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2265_valid endpointValue2266_valid endpointPass2265_4
private theorem n2265_0_0j10 : SpanFeatureComponent (atomOwner ⟨2265,by decide⟩) 123 (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) (⟨129608999,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2265_valid endpointValue2266_valid endpointPass2265_10
theorem atomReplay2265 : Numerics.SpanFeatureBounds (atomOwner ⟨2265,by decide⟩) (atomSpan ⟨2265,by decide⟩) (atomLeft ⟨2265,by decide⟩) (atomRight ⟨2265,by decide⟩) := by
  have hs : atomSpan ⟨2265,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2265,by decide⟩ = (⟨27995110003,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2265,by decide⟩ = (⟨129608999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2265_0_0j0
  · exact n2265_0_0j1
  · exact n2265_0_0j2
  · exact n2265_0_0j3
  · exact n2265_0_0j4
  · exact n2265_0_0j5
  · exact n2265_0_0j6
  · exact n2265_0_0j7
  · exact n2265_0_0j8
  · exact n2265_0_0j9
  · exact n2265_0_0j10
private theorem n2266_0_0j0 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t0
private theorem n2266_0_0j1 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t1
private theorem n2266_0_0j2 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t2
private theorem n2266_0_0j3 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t3
private theorem n2266_0_0j5 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t5
private theorem n2266_0_0j6 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2266_0_0v (fun _ => activeSpan123) n2266_0_0t6
private theorem n2266_0_0j7 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t7
private theorem n2266_0_0j8 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t8
private theorem n2266_0_0j9 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2266_0_0v (by simp) n2266_0_0t9
private theorem n2266_0_0j4 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2266_valid endpointValue2267_valid endpointPass2266_4
private theorem n2266_0_0j10 : SpanFeatureComponent (atomOwner ⟨2266,by decide⟩) 123 (⟨129608999,209715200,by decide,by decide⟩ : ℚ) (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2266_valid endpointValue2267_valid endpointPass2266_10
theorem atomReplay2266 : Numerics.SpanFeatureBounds (atomOwner ⟨2266,by decide⟩) (atomSpan ⟨2266,by decide⟩) (atomLeft ⟨2266,by decide⟩) (atomRight ⟨2266,by decide⟩) := by
  have hs : atomSpan ⟨2266,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2266,by decide⟩ = (⟨129608999,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2266,by decide⟩ = (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2266_0_0j0
  · exact n2266_0_0j1
  · exact n2266_0_0j2
  · exact n2266_0_0j3
  · exact n2266_0_0j4
  · exact n2266_0_0j5
  · exact n2266_0_0j6
  · exact n2266_0_0j7
  · exact n2266_0_0j8
  · exact n2266_0_0j9
  · exact n2266_0_0j10
private theorem n2267_0_0j0 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t0
private theorem n2267_0_0j1 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t1
private theorem n2267_0_0j2 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t2
private theorem n2267_0_0j3 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t3
private theorem n2267_0_0j5 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t5
private theorem n2267_0_0j6 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2267_0_0v (fun _ => activeSpan123) n2267_0_0t6
private theorem n2267_0_0j7 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t7
private theorem n2267_0_0j8 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t8
private theorem n2267_0_0j9 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2267_0_0v (by simp) n2267_0_0t9
private theorem n2267_0_0j4 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2267_valid endpointValue2268_valid endpointPass2267_4
private theorem n2267_0_0j10 : SpanFeatureComponent (atomOwner ⟨2267,by decide⟩) 123 (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) (⟨54680489,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2267_valid endpointValue2268_valid endpointPass2267_10
theorem atomReplay2267 : Numerics.SpanFeatureBounds (atomOwner ⟨2267,by decide⟩) (atomSpan ⟨2267,by decide⟩) (atomLeft ⟨2267,by decide⟩) (atomRight ⟨2267,by decide⟩) := by
  have hs : atomSpan ⟨2267,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2267,by decide⟩ = (⟨27995977241,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2267,by decide⟩ = (⟨54680489,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2267_0_0j0
  · exact n2267_0_0j1
  · exact n2267_0_0j2
  · exact n2267_0_0j3
  · exact n2267_0_0j4
  · exact n2267_0_0j5
  · exact n2267_0_0j6
  · exact n2267_0_0j7
  · exact n2267_0_0j8
  · exact n2267_0_0j9
  · exact n2267_0_0j10
private theorem n2268_0_0j0 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t0
private theorem n2268_0_0j1 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t1
private theorem n2268_0_0j2 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t2
private theorem n2268_0_0j3 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t3
private theorem n2268_0_0j5 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t5
private theorem n2268_0_0j6 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2268_0_0v (fun _ => activeSpan123) n2268_0_0t6
private theorem n2268_0_0j7 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t7
private theorem n2268_0_0j8 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t8
private theorem n2268_0_0j9 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2268_0_0v (by simp) n2268_0_0t9
private theorem n2268_0_0j4 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2268_valid endpointValue2269_valid endpointPass2268_4
private theorem n2268_0_0j10 : SpanFeatureComponent (atomOwner ⟨2268,by decide⟩) 123 (⟨54680489,88473600,by decide,by decide⟩ : ℚ) (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2268_valid endpointValue2269_valid endpointPass2268_10
theorem atomReplay2268 : Numerics.SpanFeatureBounds (atomOwner ⟨2268,by decide⟩) (atomSpan ⟨2268,by decide⟩) (atomLeft ⟨2268,by decide⟩) (atomRight ⟨2268,by decide⟩) := by
  have hs : atomSpan ⟨2268,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2268,by decide⟩ = (⟨54680489,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2268,by decide⟩ = (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2268_0_0j0
  · exact n2268_0_0j1
  · exact n2268_0_0j2
  · exact n2268_0_0j3
  · exact n2268_0_0j4
  · exact n2268_0_0j5
  · exact n2268_0_0j6
  · exact n2268_0_0j7
  · exact n2268_0_0j8
  · exact n2268_0_0j9
  · exact n2268_0_0j10
private theorem n2269_0_0j0 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t0
private theorem n2269_0_0j1 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t1
private theorem n2269_0_0j2 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t2
private theorem n2269_0_0j3 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t3
private theorem n2269_0_0j5 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t5
private theorem n2269_0_0j6 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2269_0_0v (fun _ => activeSpan123) n2269_0_0t6
private theorem n2269_0_0j7 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t7
private theorem n2269_0_0j8 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t8
private theorem n2269_0_0j9 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2269_0_0v (by simp) n2269_0_0t9
private theorem n2269_0_0j4 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2269_valid endpointValue2270_valid endpointPass2269_4
private theorem n2269_0_0j10 : SpanFeatureComponent (atomOwner ⟨2269,by decide⟩) 123 (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2269_valid endpointValue2270_valid endpointPass2269_10
theorem atomReplay2269 : Numerics.SpanFeatureBounds (atomOwner ⟨2269,by decide⟩) (atomSpan ⟨2269,by decide⟩) (atomLeft ⟨2269,by decide⟩) (atomRight ⟨2269,by decide⟩) := by
  have hs : atomSpan ⟨2269,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2269,by decide⟩ = (⟨1036920117,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2269,by decide⟩ = (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2269_0_0j0
  · exact n2269_0_0j1
  · exact n2269_0_0j2
  · exact n2269_0_0j3
  · exact n2269_0_0j4
  · exact n2269_0_0j5
  · exact n2269_0_0j6
  · exact n2269_0_0j7
  · exact n2269_0_0j8
  · exact n2269_0_0j9
  · exact n2269_0_0j10
private theorem n2270_0_0j0 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t0
private theorem n2270_0_0j1 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t1
private theorem n2270_0_0j2 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t2
private theorem n2270_0_0j3 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t3
private theorem n2270_0_0j5 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t5
private theorem n2270_0_0j6 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2270_0_0v (fun _ => activeSpan123) n2270_0_0t6
private theorem n2270_0_0j7 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t7
private theorem n2270_0_0j8 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t8
private theorem n2270_0_0j9 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2270_0_0v (by simp) n2270_0_0t9
private theorem n2270_0_0j4 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2270_valid endpointValue2271_valid endpointPass2270_4
private theorem n2270_0_0j10 : SpanFeatureComponent (atomOwner ⟨2270,by decide⟩) 123 (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2270_valid endpointValue2271_valid endpointPass2270_10
theorem atomReplay2270 : Numerics.SpanFeatureBounds (atomOwner ⟨2270,by decide⟩) (atomSpan ⟨2270,by decide⟩) (atomLeft ⟨2270,by decide⟩) (atomRight ⟨2270,by decide⟩) := by
  have hs : atomSpan ⟨2270,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2270,by decide⟩ = (⟨3499659451,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2270,by decide⟩ = (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2270_0_0j0
  · exact n2270_0_0j1
  · exact n2270_0_0j2
  · exact n2270_0_0j3
  · exact n2270_0_0j4
  · exact n2270_0_0j5
  · exact n2270_0_0j6
  · exact n2270_0_0j7
  · exact n2270_0_0j8
  · exact n2270_0_0j9
  · exact n2270_0_0j10
private theorem n2271_0_0j0 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t0
private theorem n2271_0_0j1 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t1
private theorem n2271_0_0j2 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t2
private theorem n2271_0_0j3 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t3
private theorem n2271_0_0j5 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t5
private theorem n2271_0_0j6 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2271_0_0v (fun _ => activeSpan123) n2271_0_0t6
private theorem n2271_0_0j7 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t7
private theorem n2271_0_0j8 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t8
private theorem n2271_0_0j9 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2271_0_0v (by simp) n2271_0_0t9
private theorem n2271_0_0j4 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2271_valid endpointValue2272_valid endpointPass2271_4
private theorem n2271_0_0j10 : SpanFeatureComponent (atomOwner ⟨2271,by decide⟩) 123 (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) (⟨16202627,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2271_valid endpointValue2272_valid endpointPass2271_10
theorem atomReplay2271 : Numerics.SpanFeatureBounds (atomOwner ⟨2271,by decide⟩) (atomSpan ⟨2271,by decide⟩) (atomLeft ⟨2271,by decide⟩) (atomRight ⟨2271,by decide⟩) := by
  have hs : atomSpan ⟨2271,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2271,by decide⟩ = (⟨27997707709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2271,by decide⟩ = (⟨16202627,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2271_0_0j0
  · exact n2271_0_0j1
  · exact n2271_0_0j2
  · exact n2271_0_0j3
  · exact n2271_0_0j4
  · exact n2271_0_0j5
  · exact n2271_0_0j6
  · exact n2271_0_0j7
  · exact n2271_0_0j8
  · exact n2271_0_0j9
  · exact n2271_0_0j10

theorem replayPart70 : CoversIndices AtomReplayed 2240 2272 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2240 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2240
  · intro h
    exact atomReplay2241
  · intro h
    exact atomReplay2242
  · intro h
    exact atomReplay2243
  · intro h
    exact atomReplay2244
  · intro h
    exact atomReplay2245
  · intro h
    exact atomReplay2246
  · intro h
    exact atomReplay2247
  · intro h
    exact atomReplay2248
  · intro h
    exact atomReplay2249
  · intro h
    exact atomReplay2250
  · intro h
    exact atomReplay2251
  · intro h
    exact atomReplay2252
  · intro h
    exact atomReplay2253
  · intro h
    exact atomReplay2254
  · intro h
    exact atomReplay2255
  · intro h
    exact atomReplay2256
  · intro h
    exact atomReplay2257
  · intro h
    exact atomReplay2258
  · intro h
    exact atomReplay2259
  · intro h
    exact atomReplay2260
  · intro h
    exact atomReplay2261
  · intro h
    exact atomReplay2262
  · intro h
    exact atomReplay2263
  · intro h
    exact atomReplay2264
  · intro h
    exact atomReplay2265
  · intro h
    exact atomReplay2266
  · intro h
    exact atomReplay2267
  · intro h
    exact atomReplay2268
  · intro h
    exact atomReplay2269
  · intro h
    exact atomReplay2270
  · intro h
    exact atomReplay2271
end Frankl.CertificateFeature
