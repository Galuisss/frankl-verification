import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part069
import Frankl.CertificateFeatureReplay.Part067
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2208_0_0j0 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t0
private theorem n2208_0_0j1 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t1
private theorem n2208_0_0j2 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t2
private theorem n2208_0_0j3 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t3
private theorem n2208_0_0j5 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t5
private theorem n2208_0_0j6 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2208_0_0v (fun _ => activeSpan123) n2208_0_0t6
private theorem n2208_0_0j7 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t7
private theorem n2208_0_0j8 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t8
private theorem n2208_0_0j9 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2208_0_0v (by simp) n2208_0_0t9
private theorem n2208_0_0j4 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2208_valid endpointValue2209_valid endpointPass2208_4
private theorem n2208_0_0j10 : SpanFeatureComponent (atomOwner ⟨2208,by decide⟩) 123 (⟨437031937,707788800,by decide,by decide⟩ : ℚ) (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2208_valid endpointValue2209_valid endpointPass2208_10
theorem atomReplay2208 : Numerics.SpanFeatureBounds (atomOwner ⟨2208,by decide⟩) (atomSpan ⟨2208,by decide⟩) (atomLeft ⟨2208,by decide⟩) (atomRight ⟨2208,by decide⟩) := by
  have hs : atomSpan ⟨2208,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2208,by decide⟩ = (⟨437031937,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2208,by decide⟩ = (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2208_0_0j0
  · exact n2208_0_0j1
  · exact n2208_0_0j2
  · exact n2208_0_0j3
  · exact n2208_0_0j4
  · exact n2208_0_0j5
  · exact n2208_0_0j6
  · exact n2208_0_0j7
  · exact n2208_0_0j8
  · exact n2208_0_0j9
  · exact n2208_0_0j10
private theorem n2209_0_0j0 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t0
private theorem n2209_0_0j1 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t1
private theorem n2209_0_0j2 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t2
private theorem n2209_0_0j3 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t3
private theorem n2209_0_0j5 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t5
private theorem n2209_0_0j6 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2209_0_0v (fun _ => activeSpan123) n2209_0_0t6
private theorem n2209_0_0j7 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t7
private theorem n2209_0_0j8 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t8
private theorem n2209_0_0j9 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2209_0_0v (by simp) n2209_0_0t9
private theorem n2209_0_0j4 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2209_valid endpointValue2210_valid endpointPass2209_4
private theorem n2209_0_0j10 : SpanFeatureComponent (atomOwner ⟨2209,by decide⟩) 123 (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2209_valid endpointValue2210_valid endpointPass2209_10
theorem atomReplay2209 : Numerics.SpanFeatureBounds (atomOwner ⟨2209,by decide⟩) (atomSpan ⟨2209,by decide⟩) (atomLeft ⟨2209,by decide⟩) (atomRight ⟨2209,by decide⟩) := by
  have hs : atomSpan ⟨2209,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2209,by decide⟩ = (⟨1035943937,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2209,by decide⟩ = (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2209_0_0j0
  · exact n2209_0_0j1
  · exact n2209_0_0j2
  · exact n2209_0_0j3
  · exact n2209_0_0j4
  · exact n2209_0_0j5
  · exact n2209_0_0j6
  · exact n2209_0_0j7
  · exact n2209_0_0j8
  · exact n2209_0_0j9
  · exact n2209_0_0j10
private theorem n2210_0_0j0 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t0
private theorem n2210_0_0j1 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t1
private theorem n2210_0_0j2 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t2
private theorem n2210_0_0j3 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t3
private theorem n2210_0_0j5 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t5
private theorem n2210_0_0j6 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2210_0_0v (fun _ => activeSpan123) n2210_0_0t6
private theorem n2210_0_0j7 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t7
private theorem n2210_0_0j8 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t8
private theorem n2210_0_0j9 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2210_0_0v (by simp) n2210_0_0t9
private theorem n2210_0_0j4 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2210_valid endpointValue2211_valid endpointPass2210_4
private theorem n2210_0_0j10 : SpanFeatureComponent (atomOwner ⟨2210,by decide⟩) 123 (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2210_valid endpointValue2211_valid endpointPass2210_10
theorem atomReplay2210 : Numerics.SpanFeatureBounds (atomOwner ⟨2210,by decide⟩) (atomSpan ⟨2210,by decide⟩) (atomLeft ⟨2210,by decide⟩) (atomRight ⟨2210,by decide⟩) := by
  have hs : atomSpan ⟨2210,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2210,by decide⟩ = (⟨3496366081,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2210,by decide⟩ = (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2210_0_0j0
  · exact n2210_0_0j1
  · exact n2210_0_0j2
  · exact n2210_0_0j3
  · exact n2210_0_0j4
  · exact n2210_0_0j5
  · exact n2210_0_0j6
  · exact n2210_0_0j7
  · exact n2210_0_0j8
  · exact n2210_0_0j9
  · exact n2210_0_0j10
private theorem n2211_0_0j0 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t0
private theorem n2211_0_0j1 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t1
private theorem n2211_0_0j2 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t2
private theorem n2211_0_0j3 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t3
private theorem n2211_0_0j5 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t5
private theorem n2211_0_0j6 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2211_0_0v (fun _ => activeSpan123) n2211_0_0t6
private theorem n2211_0_0j7 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t7
private theorem n2211_0_0j8 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t8
private theorem n2211_0_0j9 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2211_0_0v (by simp) n2211_0_0t9
private theorem n2211_0_0j4 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2211_valid endpointValue2212_valid endpointPass2211_4
private theorem n2211_0_0j10 : SpanFeatureComponent (atomOwner ⟨2211,by decide⟩) 123 (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) (⟨247,400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2211_valid endpointValue2212_valid endpointPass2211_10
theorem atomReplay2211 : Numerics.SpanFeatureBounds (atomOwner ⟨2211,by decide⟩) (atomSpan ⟨2211,by decide⟩) (atomLeft ⟨2211,by decide⟩) (atomRight ⟨2211,by decide⟩) := by
  have hs : atomSpan ⟨2211,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2211,by decide⟩ = (⟨27971371009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2211,by decide⟩ = (⟨247,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2211_0_0j0
  · exact n2211_0_0j1
  · exact n2211_0_0j2
  · exact n2211_0_0j3
  · exact n2211_0_0j4
  · exact n2211_0_0j5
  · exact n2211_0_0j6
  · exact n2211_0_0j7
  · exact n2211_0_0j8
  · exact n2211_0_0j9
  · exact n2211_0_0j10
private theorem n2212_0_0j0 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t0
private theorem n2212_0_0j1 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t1
private theorem n2212_0_0j2 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t2
private theorem n2212_0_0j3 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t3
private theorem n2212_0_0j5 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t5
private theorem n2212_0_0j6 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2212_0_0v (fun _ => activeSpan123) n2212_0_0t6
private theorem n2212_0_0j7 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t7
private theorem n2212_0_0j8 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t8
private theorem n2212_0_0j9 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2212_0_0v (by simp) n2212_0_0t9
private theorem n2212_0_0j4 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2212_valid endpointValue2213_valid endpointPass2212_4
private theorem n2212_0_0j10 : SpanFeatureComponent (atomOwner ⟨2212,by decide⟩) 123 (⟨247,400,by decide,by decide⟩ : ℚ) (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2212_valid endpointValue2213_valid endpointPass2212_10
theorem atomReplay2212 : Numerics.SpanFeatureBounds (atomOwner ⟨2212,by decide⟩) (atomSpan ⟨2212,by decide⟩) (atomLeft ⟨2212,by decide⟩) (atomRight ⟨2212,by decide⟩) := by
  have hs : atomSpan ⟨2212,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2212,by decide⟩ = (⟨247,400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2212,by decide⟩ = (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2212_0_0j0
  · exact n2212_0_0j1
  · exact n2212_0_0j2
  · exact n2212_0_0j3
  · exact n2212_0_0j4
  · exact n2212_0_0j5
  · exact n2212_0_0j6
  · exact n2212_0_0j7
  · exact n2212_0_0j8
  · exact n2212_0_0j9
  · exact n2212_0_0j10
private theorem n2213_0_0j0 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t0
private theorem n2213_0_0j1 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t1
private theorem n2213_0_0j2 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t2
private theorem n2213_0_0j3 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t3
private theorem n2213_0_0j5 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t5
private theorem n2213_0_0j6 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2213_0_0v (fun _ => activeSpan123) n2213_0_0t6
private theorem n2213_0_0j7 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t7
private theorem n2213_0_0j8 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t8
private theorem n2213_0_0j9 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2213_0_0v (by simp) n2213_0_0t9
private theorem n2213_0_0j4 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2213_valid endpointValue2214_valid endpointPass2213_4
private theorem n2213_0_0j10 : SpanFeatureComponent (atomOwner ⟨2213,by decide⟩) 123 (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2213_valid endpointValue2214_valid endpointPass2213_10
theorem atomReplay2213 : Numerics.SpanFeatureBounds (atomOwner ⟨2213,by decide⟩) (atomSpan ⟨2213,by decide⟩) (atomLeft ⟨2213,by decide⟩) (atomRight ⟨2213,by decide⟩) := by
  have hs : atomSpan ⟨2213,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2213,by decide⟩ = (⟨27972255743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2213,by decide⟩ = (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2213_0_0j0
  · exact n2213_0_0j1
  · exact n2213_0_0j2
  · exact n2213_0_0j3
  · exact n2213_0_0j4
  · exact n2213_0_0j5
  · exact n2213_0_0j6
  · exact n2213_0_0j7
  · exact n2213_0_0j8
  · exact n2213_0_0j9
  · exact n2213_0_0j10
private theorem n2214_0_0j0 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t0
private theorem n2214_0_0j1 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t1
private theorem n2214_0_0j2 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t2
private theorem n2214_0_0j3 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t3
private theorem n2214_0_0j5 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t5
private theorem n2214_0_0j6 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2214_0_0v (fun _ => activeSpan123) n2214_0_0t6
private theorem n2214_0_0j7 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t7
private theorem n2214_0_0j8 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t8
private theorem n2214_0_0j9 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2214_0_0v (by simp) n2214_0_0t9
private theorem n2214_0_0j4 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2214_valid endpointValue2215_valid endpointPass2214_4
private theorem n2214_0_0j10 : SpanFeatureComponent (atomOwner ⟨2214,by decide⟩) 123 (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2214_valid endpointValue2215_valid endpointPass2214_10
theorem atomReplay2214 : Numerics.SpanFeatureBounds (atomOwner ⟨2214,by decide⟩) (atomSpan ⟨2214,by decide⟩) (atomLeft ⟨2214,by decide⟩) (atomRight ⟨2214,by decide⟩) := by
  have hs : atomSpan ⟨2214,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2214,by decide⟩ = (⟨3496587263,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2214,by decide⟩ = (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2214_0_0j0
  · exact n2214_0_0j1
  · exact n2214_0_0j2
  · exact n2214_0_0j3
  · exact n2214_0_0j4
  · exact n2214_0_0j5
  · exact n2214_0_0j6
  · exact n2214_0_0j7
  · exact n2214_0_0j8
  · exact n2214_0_0j9
  · exact n2214_0_0j10
private theorem n2215_0_0j0 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t0
private theorem n2215_0_0j1 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t1
private theorem n2215_0_0j2 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t2
private theorem n2215_0_0j3 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t3
private theorem n2215_0_0j5 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t5
private theorem n2215_0_0j6 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2215_0_0v (fun _ => activeSpan123) n2215_0_0t6
private theorem n2215_0_0j7 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t7
private theorem n2215_0_0j8 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t8
private theorem n2215_0_0j9 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2215_0_0v (by simp) n2215_0_0t9
private theorem n2215_0_0j4 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2215_valid endpointValue2216_valid endpointPass2215_4
private theorem n2215_0_0j10 : SpanFeatureComponent (atomOwner ⟨2215,by decide⟩) 123 (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) (⟨437087231,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2215_valid endpointValue2216_valid endpointPass2215_10
theorem atomReplay2215 : Numerics.SpanFeatureBounds (atomOwner ⟨2215,by decide⟩) (atomSpan ⟨2215,by decide⟩) (atomLeft ⟨2215,by decide⟩) (atomRight ⟨2215,by decide⟩) := by
  have hs : atomSpan ⟨2215,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2215,by decide⟩ = (⟨1036042239,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2215,by decide⟩ = (⟨437087231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2215_0_0j0
  · exact n2215_0_0j1
  · exact n2215_0_0j2
  · exact n2215_0_0j3
  · exact n2215_0_0j4
  · exact n2215_0_0j5
  · exact n2215_0_0j6
  · exact n2215_0_0j7
  · exact n2215_0_0j8
  · exact n2215_0_0j9
  · exact n2215_0_0j10
private theorem n2216_0_0j0 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t0
private theorem n2216_0_0j1 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t1
private theorem n2216_0_0j2 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t2
private theorem n2216_0_0j3 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t3
private theorem n2216_0_0j5 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t5
private theorem n2216_0_0j6 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2216_0_0v (fun _ => activeSpan123) n2216_0_0t6
private theorem n2216_0_0j7 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t7
private theorem n2216_0_0j8 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t8
private theorem n2216_0_0j9 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2216_0_0v (by simp) n2216_0_0t9
private theorem n2216_0_0j4 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2216_valid endpointValue2217_valid endpointPass2216_4
private theorem n2216_0_0j10 : SpanFeatureComponent (atomOwner ⟨2216,by decide⟩) 123 (⟨437087231,707788800,by decide,by decide⟩ : ℚ) (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2216_valid endpointValue2217_valid endpointPass2216_10
theorem atomReplay2216 : Numerics.SpanFeatureBounds (atomOwner ⟨2216,by decide⟩) (atomSpan ⟨2216,by decide⟩) (atomLeft ⟨2216,by decide⟩) (atomRight ⟨2216,by decide⟩) := by
  have hs : atomSpan ⟨2216,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2216,by decide⟩ = (⟨437087231,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2216,by decide⟩ = (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2216_0_0j0
  · exact n2216_0_0j1
  · exact n2216_0_0j2
  · exact n2216_0_0j3
  · exact n2216_0_0j4
  · exact n2216_0_0j5
  · exact n2216_0_0j6
  · exact n2216_0_0j7
  · exact n2216_0_0j8
  · exact n2216_0_0j9
  · exact n2216_0_0j10
private theorem n2217_0_0j0 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t0
private theorem n2217_0_0j1 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t1
private theorem n2217_0_0j2 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t2
private theorem n2217_0_0j3 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t3
private theorem n2217_0_0j5 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t5
private theorem n2217_0_0j6 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2217_0_0v (fun _ => activeSpan123) n2217_0_0t6
private theorem n2217_0_0j7 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t7
private theorem n2217_0_0j8 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t8
private theorem n2217_0_0j9 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2217_0_0v (by simp) n2217_0_0t9
private theorem n2217_0_0j4 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2217_valid endpointValue2218_valid endpointPass2217_4
private theorem n2217_0_0j10 : SpanFeatureComponent (atomOwner ⟨2217,by decide⟩) 123 (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) (⟨129511423,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2217_valid endpointValue2218_valid endpointPass2217_10
theorem atomReplay2217 : Numerics.SpanFeatureBounds (atomOwner ⟨2217,by decide⟩) (atomSpan ⟨2217,by decide⟩) (atomLeft ⟨2217,by decide⟩) (atomRight ⟨2217,by decide⟩) := by
  have hs : atomSpan ⟨2217,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2217,by decide⟩ = (⟨27974025091,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2217,by decide⟩ = (⟨129511423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2217_0_0j0
  · exact n2217_0_0j1
  · exact n2217_0_0j2
  · exact n2217_0_0j3
  · exact n2217_0_0j4
  · exact n2217_0_0j5
  · exact n2217_0_0j6
  · exact n2217_0_0j7
  · exact n2217_0_0j8
  · exact n2217_0_0j9
  · exact n2217_0_0j10
private theorem n2218_0_0j0 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t0
private theorem n2218_0_0j1 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t1
private theorem n2218_0_0j2 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t2
private theorem n2218_0_0j3 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t3
private theorem n2218_0_0j5 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t5
private theorem n2218_0_0j6 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2218_0_0v (fun _ => activeSpan123) n2218_0_0t6
private theorem n2218_0_0j7 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t7
private theorem n2218_0_0j8 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t8
private theorem n2218_0_0j9 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2218_0_0v (by simp) n2218_0_0t9
private theorem n2218_0_0j4 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2218_valid endpointValue2219_valid endpointPass2218_4
private theorem n2218_0_0j10 : SpanFeatureComponent (atomOwner ⟨2218,by decide⟩) 123 (⟨129511423,209715200,by decide,by decide⟩ : ℚ) (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2218_valid endpointValue2219_valid endpointPass2218_10
theorem atomReplay2218 : Numerics.SpanFeatureBounds (atomOwner ⟨2218,by decide⟩) (atomSpan ⟨2218,by decide⟩) (atomLeft ⟨2218,by decide⟩) (atomRight ⟨2218,by decide⟩) := by
  have hs : atomSpan ⟨2218,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2218,by decide⟩ = (⟨129511423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2218,by decide⟩ = (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2218_0_0j0
  · exact n2218_0_0j1
  · exact n2218_0_0j2
  · exact n2218_0_0j3
  · exact n2218_0_0j4
  · exact n2218_0_0j5
  · exact n2218_0_0j6
  · exact n2218_0_0j7
  · exact n2218_0_0j8
  · exact n2218_0_0j9
  · exact n2218_0_0j10
private theorem n2219_0_0j0 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t0
private theorem n2219_0_0j1 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t1
private theorem n2219_0_0j2 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t2
private theorem n2219_0_0j3 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t3
private theorem n2219_0_0j5 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t5
private theorem n2219_0_0j6 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2219_0_0v (fun _ => activeSpan123) n2219_0_0t6
private theorem n2219_0_0j7 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t7
private theorem n2219_0_0j8 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t8
private theorem n2219_0_0j9 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2219_0_0v (by simp) n2219_0_0t9
private theorem n2219_0_0j4 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2219_valid endpointValue2220_valid endpointPass2219_4
private theorem n2219_0_0j10 : SpanFeatureComponent (atomOwner ⟨2219,by decide⟩) 123 (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) (⟨54639359,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2219_valid endpointValue2220_valid endpointPass2219_10
theorem atomReplay2219 : Numerics.SpanFeatureBounds (atomOwner ⟨2219,by decide⟩) (atomSpan ⟨2219,by decide⟩) (atomLeft ⟨2219,by decide⟩) (atomRight ⟨2219,by decide⟩) := by
  have hs : atomSpan ⟨2219,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2219,by decide⟩ = (⟨27974909609,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2219,by decide⟩ = (⟨54639359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2219_0_0j0
  · exact n2219_0_0j1
  · exact n2219_0_0j2
  · exact n2219_0_0j3
  · exact n2219_0_0j4
  · exact n2219_0_0j5
  · exact n2219_0_0j6
  · exact n2219_0_0j7
  · exact n2219_0_0j8
  · exact n2219_0_0j9
  · exact n2219_0_0j10
private theorem n2220_0_0j0 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t0
private theorem n2220_0_0j1 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t1
private theorem n2220_0_0j2 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t2
private theorem n2220_0_0j3 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t3
private theorem n2220_0_0j5 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t5
private theorem n2220_0_0j6 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2220_0_0v (fun _ => activeSpan123) n2220_0_0t6
private theorem n2220_0_0j7 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t7
private theorem n2220_0_0j8 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t8
private theorem n2220_0_0j9 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2220_0_0v (by simp) n2220_0_0t9
private theorem n2220_0_0j4 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2220_valid endpointValue2221_valid endpointPass2220_4
private theorem n2220_0_0j10 : SpanFeatureComponent (atomOwner ⟨2220,by decide⟩) 123 (⟨54639359,88473600,by decide,by decide⟩ : ℚ) (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2220_valid endpointValue2221_valid endpointPass2220_10
theorem atomReplay2220 : Numerics.SpanFeatureBounds (atomOwner ⟨2220,by decide⟩) (atomSpan ⟨2220,by decide⟩) (atomLeft ⟨2220,by decide⟩) (atomRight ⟨2220,by decide⟩) := by
  have hs : atomSpan ⟨2220,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2220,by decide⟩ = (⟨54639359,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2220,by decide⟩ = (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2220_0_0j0
  · exact n2220_0_0j1
  · exact n2220_0_0j2
  · exact n2220_0_0j3
  · exact n2220_0_0j4
  · exact n2220_0_0j5
  · exact n2220_0_0j6
  · exact n2220_0_0j7
  · exact n2220_0_0j8
  · exact n2220_0_0j9
  · exact n2220_0_0j10
private theorem n2221_0_0j0 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t0
private theorem n2221_0_0j1 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t1
private theorem n2221_0_0j2 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t2
private theorem n2221_0_0j3 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t3
private theorem n2221_0_0j5 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t5
private theorem n2221_0_0j6 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2221_0_0v (fun _ => activeSpan123) n2221_0_0t6
private theorem n2221_0_0j7 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t7
private theorem n2221_0_0j8 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t8
private theorem n2221_0_0j9 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2221_0_0v (by simp) n2221_0_0t9
private theorem n2221_0_0j4 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2221_valid endpointValue2222_valid endpointPass2221_4
private theorem n2221_0_0j10 : SpanFeatureComponent (atomOwner ⟨2221,by decide⟩) 123 (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2221_valid endpointValue2222_valid endpointPass2221_10
theorem atomReplay2221 : Numerics.SpanFeatureBounds (atomOwner ⟨2221,by decide⟩) (atomSpan ⟨2221,by decide⟩) (atomLeft ⟨2221,by decide⟩) (atomRight ⟨2221,by decide⟩) := by
  have hs : atomSpan ⟨2221,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2221,by decide⟩ = (⟨1036140517,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2221,by decide⟩ = (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2221_0_0j0
  · exact n2221_0_0j1
  · exact n2221_0_0j2
  · exact n2221_0_0j3
  · exact n2221_0_0j4
  · exact n2221_0_0j5
  · exact n2221_0_0j6
  · exact n2221_0_0j7
  · exact n2221_0_0j8
  · exact n2221_0_0j9
  · exact n2221_0_0j10
private theorem n2222_0_0j0 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t0
private theorem n2222_0_0j1 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t1
private theorem n2222_0_0j2 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t2
private theorem n2222_0_0j3 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t3
private theorem n2222_0_0j5 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t5
private theorem n2222_0_0j6 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2222_0_0v (fun _ => activeSpan123) n2222_0_0t6
private theorem n2222_0_0j7 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t7
private theorem n2222_0_0j8 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t8
private theorem n2222_0_0j9 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2222_0_0v (by simp) n2222_0_0t9
private theorem n2222_0_0j4 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2222_valid endpointValue2223_valid endpointPass2222_4
private theorem n2222_0_0j10 : SpanFeatureComponent (atomOwner ⟨2222,by decide⟩) 123 (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2222_valid endpointValue2223_valid endpointPass2222_10
theorem atomReplay2222 : Numerics.SpanFeatureBounds (atomOwner ⟨2222,by decide⟩) (atomSpan ⟨2222,by decide⟩) (atomLeft ⟨2222,by decide⟩) (atomRight ⟨2222,by decide⟩) := by
  have hs : atomSpan ⟨2222,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2222,by decide⟩ = (⟨3497029507,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2222,by decide⟩ = (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2222_0_0j0
  · exact n2222_0_0j1
  · exact n2222_0_0j2
  · exact n2222_0_0j3
  · exact n2222_0_0j4
  · exact n2222_0_0j5
  · exact n2222_0_0j6
  · exact n2222_0_0j7
  · exact n2222_0_0j8
  · exact n2222_0_0j9
  · exact n2222_0_0j10
private theorem n2223_0_0j0 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t0
private theorem n2223_0_0j1 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t1
private theorem n2223_0_0j2 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t2
private theorem n2223_0_0j3 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t3
private theorem n2223_0_0j5 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t5
private theorem n2223_0_0j6 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2223_0_0v (fun _ => activeSpan123) n2223_0_0t6
private theorem n2223_0_0j7 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t7
private theorem n2223_0_0j8 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t8
private theorem n2223_0_0j9 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2223_0_0v (by simp) n2223_0_0t9
private theorem n2223_0_0j4 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2223_valid endpointValue2224_valid endpointPass2223_4
private theorem n2223_0_0j10 : SpanFeatureComponent (atomOwner ⟨2223,by decide⟩) 123 (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) (⟨16190463,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2223_valid endpointValue2224_valid endpointPass2223_10
theorem atomReplay2223 : Numerics.SpanFeatureBounds (atomOwner ⟨2223,by decide⟩) (atomSpan ⟨2223,by decide⟩) (atomLeft ⟨2223,by decide⟩) (atomRight ⟨2223,by decide⟩) := by
  have hs : atomSpan ⟨2223,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2223,by decide⟩ = (⟨27976678093,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2223,by decide⟩ = (⟨16190463,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2223_0_0j0
  · exact n2223_0_0j1
  · exact n2223_0_0j2
  · exact n2223_0_0j3
  · exact n2223_0_0j4
  · exact n2223_0_0j5
  · exact n2223_0_0j6
  · exact n2223_0_0j7
  · exact n2223_0_0j8
  · exact n2223_0_0j9
  · exact n2223_0_0j10
private theorem n2224_0_0j0 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t0
private theorem n2224_0_0j1 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t1
private theorem n2224_0_0j2 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t2
private theorem n2224_0_0j3 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t3
private theorem n2224_0_0j5 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t5
private theorem n2224_0_0j6 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2224_0_0v (fun _ => activeSpan123) n2224_0_0t6
private theorem n2224_0_0j7 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t7
private theorem n2224_0_0j8 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t8
private theorem n2224_0_0j9 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2224_0_0v (by simp) n2224_0_0t9
private theorem n2224_0_0j4 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2224_valid endpointValue2225_valid endpointPass2224_4
private theorem n2224_0_0j10 : SpanFeatureComponent (atomOwner ⟨2224,by decide⟩) 123 (⟨16190463,26214400,by decide,by decide⟩ : ℚ) (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2224_valid endpointValue2225_valid endpointPass2224_10
theorem atomReplay2224 : Numerics.SpanFeatureBounds (atomOwner ⟨2224,by decide⟩) (atomSpan ⟨2224,by decide⟩) (atomLeft ⟨2224,by decide⟩) (atomRight ⟨2224,by decide⟩) := by
  have hs : atomSpan ⟨2224,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2224,by decide⟩ = (⟨16190463,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2224,by decide⟩ = (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2224_0_0j0
  · exact n2224_0_0j1
  · exact n2224_0_0j2
  · exact n2224_0_0j3
  · exact n2224_0_0j4
  · exact n2224_0_0j5
  · exact n2224_0_0j6
  · exact n2224_0_0j7
  · exact n2224_0_0j8
  · exact n2224_0_0j9
  · exact n2224_0_0j10
private theorem n2225_0_0j0 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t0
private theorem n2225_0_0j1 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t1
private theorem n2225_0_0j2 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t2
private theorem n2225_0_0j3 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t3
private theorem n2225_0_0j5 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t5
private theorem n2225_0_0j6 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2225_0_0v (fun _ => activeSpan123) n2225_0_0t6
private theorem n2225_0_0j7 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t7
private theorem n2225_0_0j8 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t8
private theorem n2225_0_0j9 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2225_0_0v (by simp) n2225_0_0t9
private theorem n2225_0_0j4 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2225_valid endpointValue2226_valid endpointPass2225_4
private theorem n2225_0_0j10 : SpanFeatureComponent (atomOwner ⟨2225,by decide⟩) 123 (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2225_valid endpointValue2226_valid endpointPass2225_10
theorem atomReplay2225 : Numerics.SpanFeatureBounds (atomOwner ⟨2225,by decide⟩) (atomSpan ⟨2225,by decide⟩) (atomLeft ⟨2225,by decide⟩) (atomRight ⟨2225,by decide⟩) := by
  have hs : atomSpan ⟨2225,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2225,by decide⟩ = (⟨27977561963,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2225,by decide⟩ = (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2225_0_0j0
  · exact n2225_0_0j1
  · exact n2225_0_0j2
  · exact n2225_0_0j3
  · exact n2225_0_0j4
  · exact n2225_0_0j5
  · exact n2225_0_0j6
  · exact n2225_0_0j7
  · exact n2225_0_0j8
  · exact n2225_0_0j9
  · exact n2225_0_0j10
private theorem n2226_0_0j0 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t0
private theorem n2226_0_0j1 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t1
private theorem n2226_0_0j2 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t2
private theorem n2226_0_0j3 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t3
private theorem n2226_0_0j5 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t5
private theorem n2226_0_0j6 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2226_0_0v (fun _ => activeSpan123) n2226_0_0t6
private theorem n2226_0_0j7 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t7
private theorem n2226_0_0j8 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t8
private theorem n2226_0_0j9 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2226_0_0v (by simp) n2226_0_0t9
private theorem n2226_0_0j4 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2226_valid endpointValue2227_valid endpointPass2226_4
private theorem n2226_0_0j10 : SpanFeatureComponent (atomOwner ⟨2226,by decide⟩) 123 (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2226_valid endpointValue2227_valid endpointPass2226_10
theorem atomReplay2226 : Numerics.SpanFeatureBounds (atomOwner ⟨2226,by decide⟩) (atomSpan ⟨2226,by decide⟩) (atomLeft ⟨2226,by decide⟩) (atomRight ⟨2226,by decide⟩) := by
  have hs : atomSpan ⟨2226,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2226,by decide⟩ = (⟨3497250473,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2226,by decide⟩ = (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2226_0_0j0
  · exact n2226_0_0j1
  · exact n2226_0_0j2
  · exact n2226_0_0j3
  · exact n2226_0_0j4
  · exact n2226_0_0j5
  · exact n2226_0_0j6
  · exact n2226_0_0j7
  · exact n2226_0_0j8
  · exact n2226_0_0j9
  · exact n2226_0_0j10
private theorem n2227_0_0j0 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t0
private theorem n2227_0_0j1 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t1
private theorem n2227_0_0j2 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t2
private theorem n2227_0_0j3 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t3
private theorem n2227_0_0j5 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t5
private theorem n2227_0_0j6 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2227_0_0v (fun _ => activeSpan123) n2227_0_0t6
private theorem n2227_0_0j7 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t7
private theorem n2227_0_0j8 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t8
private theorem n2227_0_0j9 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2227_0_0v (by simp) n2227_0_0t9
private theorem n2227_0_0j4 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2227_valid endpointValue2228_valid endpointPass2227_4
private theorem n2227_0_0j10 : SpanFeatureComponent (atomOwner ⟨2227,by decide⟩) 123 (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) (⟨6830783,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2227_valid endpointValue2228_valid endpointPass2227_10
theorem atomReplay2227 : Numerics.SpanFeatureBounds (atomOwner ⟨2227,by decide⟩) (atomSpan ⟨2227,by decide⟩) (atomLeft ⟨2227,by decide⟩) (atomRight ⟨2227,by decide⟩) := by
  have hs : atomSpan ⟨2227,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2227,by decide⟩ = (⟨1036238723,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2227,by decide⟩ = (⟨6830783,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2227_0_0j0
  · exact n2227_0_0j1
  · exact n2227_0_0j2
  · exact n2227_0_0j3
  · exact n2227_0_0j4
  · exact n2227_0_0j5
  · exact n2227_0_0j6
  · exact n2227_0_0j7
  · exact n2227_0_0j8
  · exact n2227_0_0j9
  · exact n2227_0_0j10
private theorem n2228_0_0j0 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t0
private theorem n2228_0_0j1 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t1
private theorem n2228_0_0j2 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t2
private theorem n2228_0_0j3 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t3
private theorem n2228_0_0j5 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t5
private theorem n2228_0_0j6 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2228_0_0v (fun _ => activeSpan123) n2228_0_0t6
private theorem n2228_0_0j7 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t7
private theorem n2228_0_0j8 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t8
private theorem n2228_0_0j9 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2228_0_0v (by simp) n2228_0_0t9
private theorem n2228_0_0j4 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2228_valid endpointValue2229_valid endpointPass2228_4
private theorem n2228_0_0j10 : SpanFeatureComponent (atomOwner ⟨2228,by decide⟩) 123 (⟨6830783,11059200,by decide,by decide⟩ : ℚ) (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2228_valid endpointValue2229_valid endpointPass2228_10
theorem atomReplay2228 : Numerics.SpanFeatureBounds (atomOwner ⟨2228,by decide⟩) (atomSpan ⟨2228,by decide⟩) (atomLeft ⟨2228,by decide⟩) (atomRight ⟨2228,by decide⟩) := by
  have hs : atomSpan ⟨2228,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2228,by decide⟩ = (⟨6830783,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2228,by decide⟩ = (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2228_0_0j0
  · exact n2228_0_0j1
  · exact n2228_0_0j2
  · exact n2228_0_0j3
  · exact n2228_0_0j4
  · exact n2228_0_0j5
  · exact n2228_0_0j6
  · exact n2228_0_0j7
  · exact n2228_0_0j8
  · exact n2228_0_0j9
  · exact n2228_0_0j10
private theorem n2229_0_0j0 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t0
private theorem n2229_0_0j1 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t1
private theorem n2229_0_0j2 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t2
private theorem n2229_0_0j3 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t3
private theorem n2229_0_0j5 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t5
private theorem n2229_0_0j6 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2229_0_0v (fun _ => activeSpan123) n2229_0_0t6
private theorem n2229_0_0j7 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t7
private theorem n2229_0_0j8 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t8
private theorem n2229_0_0j9 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2229_0_0v (by simp) n2229_0_0t9
private theorem n2229_0_0j4 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2229_valid endpointValue2230_valid endpointPass2229_4
private theorem n2229_0_0j10 : SpanFeatureComponent (atomOwner ⟨2229,by decide⟩) 123 (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) (⟨129535973,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2229_valid endpointValue2230_valid endpointPass2229_10
theorem atomReplay2229 : Numerics.SpanFeatureBounds (atomOwner ⟨2229,by decide⟩) (atomSpan ⟨2229,by decide⟩) (atomLeft ⟨2229,by decide⟩) (atomRight ⟨2229,by decide⟩) := by
  have hs : atomSpan ⟨2229,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2229,by decide⟩ = (⟨27979328719,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2229,by decide⟩ = (⟨129535973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2229_0_0j0
  · exact n2229_0_0j1
  · exact n2229_0_0j2
  · exact n2229_0_0j3
  · exact n2229_0_0j4
  · exact n2229_0_0j5
  · exact n2229_0_0j6
  · exact n2229_0_0j7
  · exact n2229_0_0j8
  · exact n2229_0_0j9
  · exact n2229_0_0j10
private theorem n2230_0_0j0 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t0
private theorem n2230_0_0j1 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t1
private theorem n2230_0_0j2 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t2
private theorem n2230_0_0j3 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t3
private theorem n2230_0_0j5 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t5
private theorem n2230_0_0j6 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2230_0_0v (fun _ => activeSpan123) n2230_0_0t6
private theorem n2230_0_0j7 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t7
private theorem n2230_0_0j8 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t8
private theorem n2230_0_0j9 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2230_0_0v (by simp) n2230_0_0t9
private theorem n2230_0_0j4 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2230_valid endpointValue2231_valid endpointPass2230_4
private theorem n2230_0_0j10 : SpanFeatureComponent (atomOwner ⟨2230,by decide⟩) 123 (⟨129535973,209715200,by decide,by decide⟩ : ℚ) (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2230_valid endpointValue2231_valid endpointPass2230_10
theorem atomReplay2230 : Numerics.SpanFeatureBounds (atomOwner ⟨2230,by decide⟩) (atomSpan ⟨2230,by decide⟩) (atomLeft ⟨2230,by decide⟩) (atomRight ⟨2230,by decide⟩) := by
  have hs : atomSpan ⟨2230,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2230,by decide⟩ = (⟨129535973,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2230,by decide⟩ = (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2230_0_0j0
  · exact n2230_0_0j1
  · exact n2230_0_0j2
  · exact n2230_0_0j3
  · exact n2230_0_0j4
  · exact n2230_0_0j5
  · exact n2230_0_0j6
  · exact n2230_0_0j7
  · exact n2230_0_0j8
  · exact n2230_0_0j9
  · exact n2230_0_0j10
private theorem n2231_0_0j0 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t0
private theorem n2231_0_0j1 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t1
private theorem n2231_0_0j2 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t2
private theorem n2231_0_0j3 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t3
private theorem n2231_0_0j5 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t5
private theorem n2231_0_0j6 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2231_0_0v (fun _ => activeSpan123) n2231_0_0t6
private theorem n2231_0_0j7 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t7
private theorem n2231_0_0j8 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t8
private theorem n2231_0_0j9 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2231_0_0v (by simp) n2231_0_0t9
private theorem n2231_0_0j4 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2231_valid endpointValue2232_valid endpointPass2231_4
private theorem n2231_0_0j10 : SpanFeatureComponent (atomOwner ⟨2231,by decide⟩) 123 (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) (⟨437197699,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2231_valid endpointValue2232_valid endpointPass2231_10
theorem atomReplay2231 : Numerics.SpanFeatureBounds (atomOwner ⟨2231,by decide⟩) (atomSpan ⟨2231,by decide⟩) (atomLeft ⟨2231,by decide⟩) (atomRight ⟨2231,by decide⟩) := by
  have hs : atomSpan ⟨2231,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2231,by decide⟩ = (⟨27980211509,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2231,by decide⟩ = (⟨437197699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2231_0_0j0
  · exact n2231_0_0j1
  · exact n2231_0_0j2
  · exact n2231_0_0j3
  · exact n2231_0_0j4
  · exact n2231_0_0j5
  · exact n2231_0_0j6
  · exact n2231_0_0j7
  · exact n2231_0_0j8
  · exact n2231_0_0j9
  · exact n2231_0_0j10
private theorem n2232_0_0j0 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t0
private theorem n2232_0_0j1 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t1
private theorem n2232_0_0j2 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t2
private theorem n2232_0_0j3 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t3
private theorem n2232_0_0j5 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t5
private theorem n2232_0_0j6 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2232_0_0v (fun _ => activeSpan123) n2232_0_0t6
private theorem n2232_0_0j7 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t7
private theorem n2232_0_0j8 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t8
private theorem n2232_0_0j9 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2232_0_0v (by simp) n2232_0_0t9
private theorem n2232_0_0j4 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2232_valid endpointValue2233_valid endpointPass2232_4
private theorem n2232_0_0j10 : SpanFeatureComponent (atomOwner ⟨2232,by decide⟩) 123 (⟨437197699,707788800,by decide,by decide⟩ : ℚ) (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2232_valid endpointValue2233_valid endpointPass2232_10
theorem atomReplay2232 : Numerics.SpanFeatureBounds (atomOwner ⟨2232,by decide⟩) (atomSpan ⟨2232,by decide⟩) (atomLeft ⟨2232,by decide⟩) (atomRight ⟨2232,by decide⟩) := by
  have hs : atomSpan ⟨2232,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2232,by decide⟩ = (⟨437197699,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2232,by decide⟩ = (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2232_0_0j0
  · exact n2232_0_0j1
  · exact n2232_0_0j2
  · exact n2232_0_0j3
  · exact n2232_0_0j4
  · exact n2232_0_0j5
  · exact n2232_0_0j6
  · exact n2232_0_0j7
  · exact n2232_0_0j8
  · exact n2232_0_0j9
  · exact n2232_0_0j10
private theorem n2233_0_0j0 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t0
private theorem n2233_0_0j1 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t1
private theorem n2233_0_0j2 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t2
private theorem n2233_0_0j3 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t3
private theorem n2233_0_0j5 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t5
private theorem n2233_0_0j6 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2233_0_0v (fun _ => activeSpan123) n2233_0_0t6
private theorem n2233_0_0j7 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t7
private theorem n2233_0_0j8 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t8
private theorem n2233_0_0j9 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2233_0_0v (by simp) n2233_0_0t9
private theorem n2233_0_0j4 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2233_valid endpointValue2234_valid endpointPass2233_4
private theorem n2233_0_0j10 : SpanFeatureComponent (atomOwner ⟨2233,by decide⟩) 123 (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2233_valid endpointValue2234_valid endpointPass2233_10
theorem atomReplay2233 : Numerics.SpanFeatureBounds (atomOwner ⟨2233,by decide⟩) (atomSpan ⟨2233,by decide⟩) (atomLeft ⟨2233,by decide⟩) (atomRight ⟨2233,by decide⟩) := by
  have hs : atomSpan ⟨2233,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2233,by decide⟩ = (⟨1036336809,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2233,by decide⟩ = (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2233_0_0j0
  · exact n2233_0_0j1
  · exact n2233_0_0j2
  · exact n2233_0_0j3
  · exact n2233_0_0j4
  · exact n2233_0_0j5
  · exact n2233_0_0j6
  · exact n2233_0_0j7
  · exact n2233_0_0j8
  · exact n2233_0_0j9
  · exact n2233_0_0j10
private theorem n2234_0_0j0 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t0
private theorem n2234_0_0j1 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t1
private theorem n2234_0_0j2 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t2
private theorem n2234_0_0j3 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t3
private theorem n2234_0_0j5 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t5
private theorem n2234_0_0j6 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2234_0_0v (fun _ => activeSpan123) n2234_0_0t6
private theorem n2234_0_0j7 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t7
private theorem n2234_0_0j8 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t8
private theorem n2234_0_0j9 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2234_0_0v (by simp) n2234_0_0t9
private theorem n2234_0_0j4 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2234_valid endpointValue2235_valid endpointPass2234_4
private theorem n2234_0_0j10 : SpanFeatureComponent (atomOwner ⟨2234,by decide⟩) 123 (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2234_valid endpointValue2235_valid endpointPass2234_10
theorem atomReplay2234 : Numerics.SpanFeatureBounds (atomOwner ⟨2234,by decide⟩) (atomSpan ⟨2234,by decide⟩) (atomLeft ⟨2234,by decide⟩) (atomRight ⟨2234,by decide⟩) := by
  have hs : atomSpan ⟨2234,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2234,by decide⟩ = (⟨3497691853,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2234,by decide⟩ = (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2234_0_0j0
  · exact n2234_0_0j1
  · exact n2234_0_0j2
  · exact n2234_0_0j3
  · exact n2234_0_0j4
  · exact n2234_0_0j5
  · exact n2234_0_0j6
  · exact n2234_0_0j7
  · exact n2234_0_0j8
  · exact n2234_0_0j9
  · exact n2234_0_0j10
private theorem n2235_0_0j0 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t0
private theorem n2235_0_0j1 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t1
private theorem n2235_0_0j2 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t2
private theorem n2235_0_0j3 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t3
private theorem n2235_0_0j5 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t5
private theorem n2235_0_0j6 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2235_0_0v (fun _ => activeSpan123) n2235_0_0t6
private theorem n2235_0_0j7 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t7
private theorem n2235_0_0j8 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t8
private theorem n2235_0_0j9 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2235_0_0v (by simp) n2235_0_0t9
private theorem n2235_0_0j4 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2235_valid endpointValue2236_valid endpointPass2235_4
private theorem n2235_0_0j10 : SpanFeatureComponent (atomOwner ⟨2235,by decide⟩) 123 (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) (⟨2024191,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2235_valid endpointValue2236_valid endpointPass2235_10
theorem atomReplay2235 : Numerics.SpanFeatureBounds (atomOwner ⟨2235,by decide⟩) (atomSpan ⟨2235,by decide⟩) (atomLeft ⟨2235,by decide⟩) (atomRight ⟨2235,by decide⟩) := by
  have hs : atomSpan ⟨2235,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2235,by decide⟩ = (⟨27981975673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2235,by decide⟩ = (⟨2024191,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2235_0_0j0
  · exact n2235_0_0j1
  · exact n2235_0_0j2
  · exact n2235_0_0j3
  · exact n2235_0_0j4
  · exact n2235_0_0j5
  · exact n2235_0_0j6
  · exact n2235_0_0j7
  · exact n2235_0_0j8
  · exact n2235_0_0j9
  · exact n2235_0_0j10
private theorem n2236_0_0j0 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t0
private theorem n2236_0_0j1 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t1
private theorem n2236_0_0j2 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t2
private theorem n2236_0_0j3 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t3
private theorem n2236_0_0j5 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t5
private theorem n2236_0_0j6 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2236_0_0v (fun _ => activeSpan123) n2236_0_0t6
private theorem n2236_0_0j7 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t7
private theorem n2236_0_0j8 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t8
private theorem n2236_0_0j9 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2236_0_0v (by simp) n2236_0_0t9
private theorem n2236_0_0j4 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2236_valid endpointValue2237_valid endpointPass2236_4
private theorem n2236_0_0j10 : SpanFeatureComponent (atomOwner ⟨2236,by decide⟩) 123 (⟨2024191,3276800,by decide,by decide⟩ : ℚ) (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2236_valid endpointValue2237_valid endpointPass2236_10
theorem atomReplay2236 : Numerics.SpanFeatureBounds (atomOwner ⟨2236,by decide⟩) (atomSpan ⟨2236,by decide⟩) (atomLeft ⟨2236,by decide⟩) (atomRight ⟨2236,by decide⟩) := by
  have hs : atomSpan ⟨2236,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2236,by decide⟩ = (⟨2024191,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2236,by decide⟩ = (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2236_0_0j0
  · exact n2236_0_0j1
  · exact n2236_0_0j2
  · exact n2236_0_0j3
  · exact n2236_0_0j4
  · exact n2236_0_0j5
  · exact n2236_0_0j6
  · exact n2236_0_0j7
  · exact n2236_0_0j8
  · exact n2236_0_0j9
  · exact n2236_0_0j10
private theorem n2237_0_0j0 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t0
private theorem n2237_0_0j1 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t1
private theorem n2237_0_0j2 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t2
private theorem n2237_0_0j3 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t3
private theorem n2237_0_0j5 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t5
private theorem n2237_0_0j6 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2237_0_0v (fun _ => activeSpan123) n2237_0_0t6
private theorem n2237_0_0j7 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t7
private theorem n2237_0_0j8 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t8
private theorem n2237_0_0j9 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2237_0_0v (by simp) n2237_0_0t9
private theorem n2237_0_0j4 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2237_valid endpointValue2238_valid endpointPass2237_4
private theorem n2237_0_0j10 : SpanFeatureComponent (atomOwner ⟨2237,by decide⟩) 123 (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2237_valid endpointValue2238_valid endpointPass2237_10
theorem atomReplay2237 : Numerics.SpanFeatureBounds (atomOwner ⟨2237,by decide⟩) (atomSpan ⟨2237,by decide⟩) (atomLeft ⟨2237,by decide⟩) (atomRight ⟨2237,by decide⟩) := by
  have hs : atomSpan ⟨2237,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2237,by decide⟩ = (⟨27982856951,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2237,by decide⟩ = (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2237_0_0j0
  · exact n2237_0_0j1
  · exact n2237_0_0j2
  · exact n2237_0_0j3
  · exact n2237_0_0j4
  · exact n2237_0_0j5
  · exact n2237_0_0j6
  · exact n2237_0_0j7
  · exact n2237_0_0j8
  · exact n2237_0_0j9
  · exact n2237_0_0j10
private theorem n2238_0_0j0 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t0
private theorem n2238_0_0j1 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t1
private theorem n2238_0_0j2 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t2
private theorem n2238_0_0j3 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t3
private theorem n2238_0_0j5 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t5
private theorem n2238_0_0j6 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2238_0_0v (fun _ => activeSpan123) n2238_0_0t6
private theorem n2238_0_0j7 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t7
private theorem n2238_0_0j8 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t8
private theorem n2238_0_0j9 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2238_0_0v (by simp) n2238_0_0t9
private theorem n2238_0_0j4 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2238_valid endpointValue2239_valid endpointPass2238_4
private theorem n2238_0_0j10 : SpanFeatureComponent (atomOwner ⟨2238,by decide⟩) 123 (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2238_valid endpointValue2239_valid endpointPass2238_10
theorem atomReplay2238 : Numerics.SpanFeatureBounds (atomOwner ⟨2238,by decide⟩) (atomSpan ⟨2238,by decide⟩) (atomLeft ⟨2238,by decide⟩) (atomRight ⟨2238,by decide⟩) := by
  have hs : atomSpan ⟨2238,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2238,by decide⟩ = (⟨3497912171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2238,by decide⟩ = (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2238_0_0j0
  · exact n2238_0_0j1
  · exact n2238_0_0j2
  · exact n2238_0_0j3
  · exact n2238_0_0j4
  · exact n2238_0_0j5
  · exact n2238_0_0j6
  · exact n2238_0_0j7
  · exact n2238_0_0j8
  · exact n2238_0_0j9
  · exact n2238_0_0j10
private theorem n2239_0_0j0 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t0
private theorem n2239_0_0j1 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t1
private theorem n2239_0_0j2 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t2
private theorem n2239_0_0j3 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t3
private theorem n2239_0_0j5 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t5
private theorem n2239_0_0j6 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2239_0_0v (fun _ => activeSpan123) n2239_0_0t6
private theorem n2239_0_0j7 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t7
private theorem n2239_0_0j8 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t8
private theorem n2239_0_0j9 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2239_0_0v (by simp) n2239_0_0t9
private theorem n2239_0_0j4 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2239_valid endpointValue2240_valid endpointPass2239_4
private theorem n2239_0_0j10 : SpanFeatureComponent (atomOwner ⟨2239,by decide⟩) 123 (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) (⟨437252777,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2239_valid endpointValue2240_valid endpointPass2239_10
theorem atomReplay2239 : Numerics.SpanFeatureBounds (atomOwner ⟨2239,by decide⟩) (atomSpan ⟨2239,by decide⟩) (atomLeft ⟨2239,by decide⟩) (atomRight ⟨2239,by decide⟩) := by
  have hs : atomSpan ⟨2239,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2239,by decide⟩ = (⟨1036434727,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2239,by decide⟩ = (⟨437252777,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2239_0_0j0
  · exact n2239_0_0j1
  · exact n2239_0_0j2
  · exact n2239_0_0j3
  · exact n2239_0_0j4
  · exact n2239_0_0j5
  · exact n2239_0_0j6
  · exact n2239_0_0j7
  · exact n2239_0_0j8
  · exact n2239_0_0j9
  · exact n2239_0_0j10

theorem replayPart69 : CoversIndices AtomReplayed 2208 2240 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2208 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2208
  · intro h
    exact atomReplay2209
  · intro h
    exact atomReplay2210
  · intro h
    exact atomReplay2211
  · intro h
    exact atomReplay2212
  · intro h
    exact atomReplay2213
  · intro h
    exact atomReplay2214
  · intro h
    exact atomReplay2215
  · intro h
    exact atomReplay2216
  · intro h
    exact atomReplay2217
  · intro h
    exact atomReplay2218
  · intro h
    exact atomReplay2219
  · intro h
    exact atomReplay2220
  · intro h
    exact atomReplay2221
  · intro h
    exact atomReplay2222
  · intro h
    exact atomReplay2223
  · intro h
    exact atomReplay2224
  · intro h
    exact atomReplay2225
  · intro h
    exact atomReplay2226
  · intro h
    exact atomReplay2227
  · intro h
    exact atomReplay2228
  · intro h
    exact atomReplay2229
  · intro h
    exact atomReplay2230
  · intro h
    exact atomReplay2231
  · intro h
    exact atomReplay2232
  · intro h
    exact atomReplay2233
  · intro h
    exact atomReplay2234
  · intro h
    exact atomReplay2235
  · intro h
    exact atomReplay2236
  · intro h
    exact atomReplay2237
  · intro h
    exact atomReplay2238
  · intro h
    exact atomReplay2239
end Frankl.CertificateFeature
