import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part072
import Frankl.CertificateFeatureReplay.Part070
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2304_0_0j0 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t0
private theorem n2304_0_0j1 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t1
private theorem n2304_0_0j2 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t2
private theorem n2304_0_0j3 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t3
private theorem n2304_0_0j5 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t5
private theorem n2304_0_0j6 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2304_0_0v (fun _ => activeSpan123) n2304_0_0t6
private theorem n2304_0_0j7 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t7
private theorem n2304_0_0j8 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t8
private theorem n2304_0_0j9 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2304_0_0v (by simp) n2304_0_0t9
private theorem n2304_0_0j4 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2304_valid endpointValue2305_valid endpointPass2304_4
private theorem n2304_0_0j10 : SpanFeatureComponent (atomOwner ⟨2304,by decide⟩) 123 (⟨437683321,707788800,by decide,by decide⟩ : ℚ) (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2304_valid endpointValue2305_valid endpointPass2304_10
theorem atomReplay2304 : Numerics.SpanFeatureBounds (atomOwner ⟨2304,by decide⟩) (atomSpan ⟨2304,by decide⟩) (atomLeft ⟨2304,by decide⟩) (atomRight ⟨2304,by decide⟩) := by
  have hs : atomSpan ⟨2304,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2304,by decide⟩ = (⟨437683321,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2304,by decide⟩ = (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2304_0_0j0
  · exact n2304_0_0j1
  · exact n2304_0_0j2
  · exact n2304_0_0j3
  · exact n2304_0_0j4
  · exact n2304_0_0j5
  · exact n2304_0_0j6
  · exact n2304_0_0j7
  · exact n2304_0_0j8
  · exact n2304_0_0j9
  · exact n2304_0_0j10
private theorem n2305_0_0j0 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t0
private theorem n2305_0_0j1 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t1
private theorem n2305_0_0j2 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t2
private theorem n2305_0_0j3 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t3
private theorem n2305_0_0j5 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t5
private theorem n2305_0_0j6 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2305_0_0v (fun _ => activeSpan123) n2305_0_0t6
private theorem n2305_0_0j7 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t7
private theorem n2305_0_0j8 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t8
private theorem n2305_0_0j9 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2305_0_0v (by simp) n2305_0_0t9
private theorem n2305_0_0j4 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2305_valid endpointValue2306_valid endpointPass2305_4
private theorem n2305_0_0j10 : SpanFeatureComponent (atomOwner ⟨2305,by decide⟩) 123 (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2305_valid endpointValue2306_valid endpointPass2305_10
theorem atomReplay2305 : Numerics.SpanFeatureBounds (atomOwner ⟨2305,by decide⟩) (atomSpan ⟨2305,by decide⟩) (atomLeft ⟨2305,by decide⟩) (atomRight ⟨2305,by decide⟩) := by
  have hs : atomSpan ⟨2305,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2305,by decide⟩ = (⟨1037487009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2305,by decide⟩ = (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2305_0_0j0
  · exact n2305_0_0j1
  · exact n2305_0_0j2
  · exact n2305_0_0j3
  · exact n2305_0_0j4
  · exact n2305_0_0j5
  · exact n2305_0_0j6
  · exact n2305_0_0j7
  · exact n2305_0_0j8
  · exact n2305_0_0j9
  · exact n2305_0_0j10
private theorem n2306_0_0j0 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t0
private theorem n2306_0_0j1 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t1
private theorem n2306_0_0j2 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t2
private theorem n2306_0_0j3 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t3
private theorem n2306_0_0j5 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t5
private theorem n2306_0_0j6 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2306_0_0v (fun _ => activeSpan123) n2306_0_0t6
private theorem n2306_0_0j7 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t7
private theorem n2306_0_0j8 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t8
private theorem n2306_0_0j9 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2306_0_0v (by simp) n2306_0_0t9
private theorem n2306_0_0j4 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2306_valid endpointValue2307_valid endpointPass2306_4
private theorem n2306_0_0j10 : SpanFeatureComponent (atomOwner ⟨2306,by decide⟩) 123 (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2306_valid endpointValue2307_valid endpointPass2306_10
theorem atomReplay2306 : Numerics.SpanFeatureBounds (atomOwner ⟨2306,by decide⟩) (atomSpan ⟨2306,by decide⟩) (atomLeft ⟨2306,by decide⟩) (atomRight ⟨2306,by decide⟩) := by
  have hs : atomSpan ⟨2306,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2306,by decide⟩ = (⟨3501570673,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2306,by decide⟩ = (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2306_0_0j0
  · exact n2306_0_0j1
  · exact n2306_0_0j2
  · exact n2306_0_0j3
  · exact n2306_0_0j4
  · exact n2306_0_0j5
  · exact n2306_0_0j6
  · exact n2306_0_0j7
  · exact n2306_0_0j8
  · exact n2306_0_0j9
  · exact n2306_0_0j10
private theorem n2307_0_0j0 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t0
private theorem n2307_0_0j1 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t1
private theorem n2307_0_0j2 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t2
private theorem n2307_0_0j3 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t3
private theorem n2307_0_0j5 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t5
private theorem n2307_0_0j6 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2307_0_0v (fun _ => activeSpan123) n2307_0_0t6
private theorem n2307_0_0j7 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t7
private theorem n2307_0_0j8 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t8
private theorem n2307_0_0j9 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2307_0_0v (by simp) n2307_0_0t9
private theorem n2307_0_0j4 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2307_valid endpointValue2308_valid endpointPass2307_4
private theorem n2307_0_0j10 : SpanFeatureComponent (atomOwner ⟨2307,by decide⟩) 123 (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) (⟨31663,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2307_valid endpointValue2308_valid endpointPass2307_10
theorem atomReplay2307 : Numerics.SpanFeatureBounds (atomOwner ⟨2307,by decide⟩) (atomSpan ⟨2307,by decide⟩) (atomLeft ⟨2307,by decide⟩) (atomRight ⟨2307,by decide⟩) := by
  have hs : atomSpan ⟨2307,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2307,by decide⟩ = (⟨28012980961,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2307,by decide⟩ = (⟨31663,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2307_0_0j0
  · exact n2307_0_0j1
  · exact n2307_0_0j2
  · exact n2307_0_0j3
  · exact n2307_0_0j4
  · exact n2307_0_0j5
  · exact n2307_0_0j6
  · exact n2307_0_0j7
  · exact n2307_0_0j8
  · exact n2307_0_0j9
  · exact n2307_0_0j10
private theorem n2308_0_0j0 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t0
private theorem n2308_0_0j1 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t1
private theorem n2308_0_0j2 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t2
private theorem n2308_0_0j3 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t3
private theorem n2308_0_0j5 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t5
private theorem n2308_0_0j6 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2308_0_0v (fun _ => activeSpan123) n2308_0_0t6
private theorem n2308_0_0j7 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t7
private theorem n2308_0_0j8 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t8
private theorem n2308_0_0j9 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2308_0_0v (by simp) n2308_0_0t9
private theorem n2308_0_0j4 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2308_valid endpointValue2309_valid endpointPass2308_4
private theorem n2308_0_0j10 : SpanFeatureComponent (atomOwner ⟨2308,by decide⟩) 123 (⟨31663,51200,by decide,by decide⟩ : ℚ) (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2308_valid endpointValue2309_valid endpointPass2308_10
theorem atomReplay2308 : Numerics.SpanFeatureBounds (atomOwner ⟨2308,by decide⟩) (atomSpan ⟨2308,by decide⟩) (atomLeft ⟨2308,by decide⟩) (atomRight ⟨2308,by decide⟩) := by
  have hs : atomSpan ⟨2308,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2308,by decide⟩ = (⟨31663,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2308,by decide⟩ = (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2308_0_0j0
  · exact n2308_0_0j1
  · exact n2308_0_0j2
  · exact n2308_0_0j3
  · exact n2308_0_0j4
  · exact n2308_0_0j5
  · exact n2308_0_0j6
  · exact n2308_0_0j7
  · exact n2308_0_0j8
  · exact n2308_0_0j9
  · exact n2308_0_0j10
private theorem n2309_0_0j0 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t0
private theorem n2309_0_0j1 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t1
private theorem n2309_0_0j2 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t2
private theorem n2309_0_0j3 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t3
private theorem n2309_0_0j5 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t5
private theorem n2309_0_0j6 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2309_0_0v (fun _ => activeSpan123) n2309_0_0t6
private theorem n2309_0_0j7 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t7
private theorem n2309_0_0j8 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t8
private theorem n2309_0_0j9 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2309_0_0v (by simp) n2309_0_0t9
private theorem n2309_0_0j4 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2309_valid endpointValue2310_valid endpointPass2309_4
private theorem n2309_0_0j10 : SpanFeatureComponent (atomOwner ⟨2309,by decide⟩) 123 (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2309_valid endpointValue2310_valid endpointPass2309_10
theorem atomReplay2309 : Numerics.SpanFeatureBounds (atomOwner ⟨2309,by decide⟩) (atomSpan ⟨2309,by decide⟩) (atomLeft ⟨2309,by decide⟩) (atomRight ⟨2309,by decide⟩) := by
  have hs : atomSpan ⟨2309,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2309,by decide⟩ = (⟨28013810399,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2309,by decide⟩ = (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2309_0_0j0
  · exact n2309_0_0j1
  · exact n2309_0_0j2
  · exact n2309_0_0j3
  · exact n2309_0_0j4
  · exact n2309_0_0j5
  · exact n2309_0_0j6
  · exact n2309_0_0j7
  · exact n2309_0_0j8
  · exact n2309_0_0j9
  · exact n2309_0_0j10
private theorem n2310_0_0j0 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t0
private theorem n2310_0_0j1 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t1
private theorem n2310_0_0j2 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t2
private theorem n2310_0_0j3 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t3
private theorem n2310_0_0j5 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t5
private theorem n2310_0_0j6 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2310_0_0v (fun _ => activeSpan123) n2310_0_0t6
private theorem n2310_0_0j7 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t7
private theorem n2310_0_0j8 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t8
private theorem n2310_0_0j9 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2310_0_0v (by simp) n2310_0_0t9
private theorem n2310_0_0j4 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2310_valid endpointValue2311_valid endpointPass2310_4
private theorem n2310_0_0j10 : SpanFeatureComponent (atomOwner ⟨2310,by decide⟩) 123 (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2310_valid endpointValue2311_valid endpointPass2310_10
theorem atomReplay2310 : Numerics.SpanFeatureBounds (atomOwner ⟨2310,by decide⟩) (atomSpan ⟨2310,by decide⟩) (atomLeft ⟨2310,by decide⟩) (atomRight ⟨2310,by decide⟩) := by
  have hs : atomSpan ⟨2310,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2310,by decide⟩ = (⟨3501778031,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2310,by decide⟩ = (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2310_0_0j0
  · exact n2310_0_0j1
  · exact n2310_0_0j2
  · exact n2310_0_0j3
  · exact n2310_0_0j4
  · exact n2310_0_0j5
  · exact n2310_0_0j6
  · exact n2310_0_0j7
  · exact n2310_0_0j8
  · exact n2310_0_0j9
  · exact n2310_0_0j10
private theorem n2311_0_0j0 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t0
private theorem n2311_0_0j1 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t1
private theorem n2311_0_0j2 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t2
private theorem n2311_0_0j3 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t3
private theorem n2311_0_0j5 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t5
private theorem n2311_0_0j6 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2311_0_0v (fun _ => activeSpan123) n2311_0_0t6
private theorem n2311_0_0j7 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t7
private theorem n2311_0_0j8 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t8
private theorem n2311_0_0j9 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2311_0_0v (by simp) n2311_0_0t9
private theorem n2311_0_0j4 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2311_valid endpointValue2312_valid endpointPass2311_4
private theorem n2311_0_0j10 : SpanFeatureComponent (atomOwner ⟨2311,by decide⟩) 123 (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) (⟨437735159,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2311_valid endpointValue2312_valid endpointPass2311_10
theorem atomReplay2311 : Numerics.SpanFeatureBounds (atomOwner ⟨2311,by decide⟩) (atomSpan ⟨2311,by decide⟩) (atomLeft ⟨2311,by decide⟩) (atomRight ⟨2311,by decide⟩) := by
  have hs : atomSpan ⟨2311,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2311,by decide⟩ = (⟨1037579167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2311,by decide⟩ = (⟨437735159,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2311_0_0j0
  · exact n2311_0_0j1
  · exact n2311_0_0j2
  · exact n2311_0_0j3
  · exact n2311_0_0j4
  · exact n2311_0_0j5
  · exact n2311_0_0j6
  · exact n2311_0_0j7
  · exact n2311_0_0j8
  · exact n2311_0_0j9
  · exact n2311_0_0j10
private theorem n2312_0_0j0 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t0
private theorem n2312_0_0j1 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t1
private theorem n2312_0_0j2 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t2
private theorem n2312_0_0j3 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t3
private theorem n2312_0_0j5 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t5
private theorem n2312_0_0j6 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2312_0_0v (fun _ => activeSpan123) n2312_0_0t6
private theorem n2312_0_0j7 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t7
private theorem n2312_0_0j8 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t8
private theorem n2312_0_0j9 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2312_0_0v (by simp) n2312_0_0t9
private theorem n2312_0_0j4 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2312_valid endpointValue2313_valid endpointPass2312_4
private theorem n2312_0_0j10 : SpanFeatureComponent (atomOwner ⟨2312,by decide⟩) 123 (⟨437735159,707788800,by decide,by decide⟩ : ℚ) (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2312_valid endpointValue2313_valid endpointPass2312_10
theorem atomReplay2312 : Numerics.SpanFeatureBounds (atomOwner ⟨2312,by decide⟩) (atomSpan ⟨2312,by decide⟩) (atomLeft ⟨2312,by decide⟩) (atomRight ⟨2312,by decide⟩) := by
  have hs : atomSpan ⟨2312,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2312,by decide⟩ = (⟨437735159,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2312,by decide⟩ = (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2312_0_0j0
  · exact n2312_0_0j1
  · exact n2312_0_0j2
  · exact n2312_0_0j3
  · exact n2312_0_0j4
  · exact n2312_0_0j5
  · exact n2312_0_0j6
  · exact n2312_0_0j7
  · exact n2312_0_0j8
  · exact n2312_0_0j9
  · exact n2312_0_0j10
private theorem n2313_0_0j0 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t0
private theorem n2313_0_0j1 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t1
private theorem n2313_0_0j2 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t2
private theorem n2313_0_0j3 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t3
private theorem n2313_0_0j5 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t5
private theorem n2313_0_0j6 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2313_0_0v (fun _ => activeSpan123) n2313_0_0t6
private theorem n2313_0_0j7 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t7
private theorem n2313_0_0j8 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t8
private theorem n2313_0_0j9 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2313_0_0v (by simp) n2313_0_0t9
private theorem n2313_0_0j4 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2313_valid endpointValue2314_valid endpointPass2313_4
private theorem n2313_0_0j10 : SpanFeatureComponent (atomOwner ⟨2313,by decide⟩) 123 (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) (⟨129703119,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2313_valid endpointValue2314_valid endpointPass2313_10
theorem atomReplay2313 : Numerics.SpanFeatureBounds (atomOwner ⟨2313,by decide⟩) (atomSpan ⟨2313,by decide⟩) (atomLeft ⟨2313,by decide⟩) (atomRight ⟨2313,by decide⟩) := by
  have hs : atomSpan ⟨2313,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2313,by decide⟩ = (⟨28015462243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2313,by decide⟩ = (⟨129703119,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2313_0_0j0
  · exact n2313_0_0j1
  · exact n2313_0_0j2
  · exact n2313_0_0j3
  · exact n2313_0_0j4
  · exact n2313_0_0j5
  · exact n2313_0_0j6
  · exact n2313_0_0j7
  · exact n2313_0_0j8
  · exact n2313_0_0j9
  · exact n2313_0_0j10
private theorem n2314_0_0j0 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t0
private theorem n2314_0_0j1 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t1
private theorem n2314_0_0j2 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t2
private theorem n2314_0_0j3 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t3
private theorem n2314_0_0j5 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t5
private theorem n2314_0_0j6 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2314_0_0v (fun _ => activeSpan123) n2314_0_0t6
private theorem n2314_0_0j7 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t7
private theorem n2314_0_0j8 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t8
private theorem n2314_0_0j9 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2314_0_0v (by simp) n2314_0_0t9
private theorem n2314_0_0j4 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2314_valid endpointValue2315_valid endpointPass2314_4
private theorem n2314_0_0j10 : SpanFeatureComponent (atomOwner ⟨2314,by decide⟩) 123 (⟨129703119,209715200,by decide,by decide⟩ : ℚ) (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2314_valid endpointValue2315_valid endpointPass2314_10
theorem atomReplay2314 : Numerics.SpanFeatureBounds (atomOwner ⟨2314,by decide⟩) (atomSpan ⟨2314,by decide⟩) (atomLeft ⟨2314,by decide⟩) (atomRight ⟨2314,by decide⟩) := by
  have hs : atomSpan ⟨2314,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2314,by decide⟩ = (⟨129703119,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2314,by decide⟩ = (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2314_0_0j0
  · exact n2314_0_0j1
  · exact n2314_0_0j2
  · exact n2314_0_0j3
  · exact n2314_0_0j4
  · exact n2314_0_0j5
  · exact n2314_0_0j6
  · exact n2314_0_0j7
  · exact n2314_0_0j8
  · exact n2314_0_0j9
  · exact n2314_0_0j10
private theorem n2315_0_0j0 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t0
private theorem n2315_0_0j1 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t1
private theorem n2315_0_0j2 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t2
private theorem n2315_0_0j3 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t3
private theorem n2315_0_0j5 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t5
private theorem n2315_0_0j6 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2315_0_0v (fun _ => activeSpan123) n2315_0_0t6
private theorem n2315_0_0j7 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t7
private theorem n2315_0_0j8 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t8
private theorem n2315_0_0j9 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2315_0_0v (by simp) n2315_0_0t9
private theorem n2315_0_0j4 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2315_valid endpointValue2316_valid endpointPass2315_4
private theorem n2315_0_0j10 : SpanFeatureComponent (atomOwner ⟨2315,by decide⟩) 123 (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) (⟨54720107,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2315_valid endpointValue2316_valid endpointPass2315_10
theorem atomReplay2315 : Numerics.SpanFeatureBounds (atomOwner ⟨2315,by decide⟩) (atomSpan ⟨2315,by decide⟩) (atomLeft ⟨2315,by decide⟩) (atomRight ⟨2315,by decide⟩) := by
  have hs : atomSpan ⟨2315,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2315,by decide⟩ = (⟨28016284553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2315,by decide⟩ = (⟨54720107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2315_0_0j0
  · exact n2315_0_0j1
  · exact n2315_0_0j2
  · exact n2315_0_0j3
  · exact n2315_0_0j4
  · exact n2315_0_0j5
  · exact n2315_0_0j6
  · exact n2315_0_0j7
  · exact n2315_0_0j8
  · exact n2315_0_0j9
  · exact n2315_0_0j10
private theorem n2316_0_0j0 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t0
private theorem n2316_0_0j1 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t1
private theorem n2316_0_0j2 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t2
private theorem n2316_0_0j3 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t3
private theorem n2316_0_0j5 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t5
private theorem n2316_0_0j6 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2316_0_0v (fun _ => activeSpan123) n2316_0_0t6
private theorem n2316_0_0j7 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t7
private theorem n2316_0_0j8 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t8
private theorem n2316_0_0j9 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2316_0_0v (by simp) n2316_0_0t9
private theorem n2316_0_0j4 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2316_valid endpointValue2317_valid endpointPass2316_4
private theorem n2316_0_0j10 : SpanFeatureComponent (atomOwner ⟨2316,by decide⟩) 123 (⟨54720107,88473600,by decide,by decide⟩ : ℚ) (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2316_valid endpointValue2317_valid endpointPass2316_10
theorem atomReplay2316 : Numerics.SpanFeatureBounds (atomOwner ⟨2316,by decide⟩) (atomSpan ⟨2316,by decide⟩) (atomLeft ⟨2316,by decide⟩) (atomRight ⟨2316,by decide⟩) := by
  have hs : atomSpan ⟨2316,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2316,by decide⟩ = (⟨54720107,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2316,by decide⟩ = (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2316_0_0j0
  · exact n2316_0_0j1
  · exact n2316_0_0j2
  · exact n2316_0_0j3
  · exact n2316_0_0j4
  · exact n2316_0_0j5
  · exact n2316_0_0j6
  · exact n2316_0_0j7
  · exact n2316_0_0j8
  · exact n2316_0_0j9
  · exact n2316_0_0j10
private theorem n2317_0_0j0 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t0
private theorem n2317_0_0j1 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t1
private theorem n2317_0_0j2 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t2
private theorem n2317_0_0j3 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t3
private theorem n2317_0_0j5 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t5
private theorem n2317_0_0j6 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2317_0_0v (fun _ => activeSpan123) n2317_0_0t6
private theorem n2317_0_0j7 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t7
private theorem n2317_0_0j8 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t8
private theorem n2317_0_0j9 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2317_0_0v (by simp) n2317_0_0t9
private theorem n2317_0_0j4 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2317_valid endpointValue2318_valid endpointPass2317_4
private theorem n2317_0_0j10 : SpanFeatureComponent (atomOwner ⟨2317,by decide⟩) 123 (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2317_valid endpointValue2318_valid endpointPass2317_10
theorem atomReplay2317 : Numerics.SpanFeatureBounds (atomOwner ⟨2317,by decide⟩) (atomSpan ⟨2317,by decide⟩) (atomLeft ⟨2317,by decide⟩) (atomRight ⟨2317,by decide⟩) := by
  have hs : atomSpan ⟨2317,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2317,by decide⟩ = (⟨1037670533,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2317,by decide⟩ = (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2317_0_0j0
  · exact n2317_0_0j1
  · exact n2317_0_0j2
  · exact n2317_0_0j3
  · exact n2317_0_0j4
  · exact n2317_0_0j5
  · exact n2317_0_0j6
  · exact n2317_0_0j7
  · exact n2317_0_0j8
  · exact n2317_0_0j9
  · exact n2317_0_0j10
private theorem n2318_0_0j0 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t0
private theorem n2318_0_0j1 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t1
private theorem n2318_0_0j2 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t2
private theorem n2318_0_0j3 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t3
private theorem n2318_0_0j5 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t5
private theorem n2318_0_0j6 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2318_0_0v (fun _ => activeSpan123) n2318_0_0t6
private theorem n2318_0_0j7 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t7
private theorem n2318_0_0j8 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t8
private theorem n2318_0_0j9 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2318_0_0v (by simp) n2318_0_0t9
private theorem n2318_0_0j4 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2318_valid endpointValue2319_valid endpointPass2318_4
private theorem n2318_0_0j10 : SpanFeatureComponent (atomOwner ⟨2318,by decide⟩) 123 (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2318_valid endpointValue2319_valid endpointPass2318_10
theorem atomReplay2318 : Numerics.SpanFeatureBounds (atomOwner ⟨2318,by decide⟩) (atomSpan ⟨2318,by decide⟩) (atomLeft ⟨2318,by decide⟩) (atomRight ⟨2318,by decide⟩) := by
  have hs : atomSpan ⟨2318,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2318,by decide⟩ = (⟨3502189171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2318,by decide⟩ = (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2318_0_0j0
  · exact n2318_0_0j1
  · exact n2318_0_0j2
  · exact n2318_0_0j3
  · exact n2318_0_0j4
  · exact n2318_0_0j5
  · exact n2318_0_0j6
  · exact n2318_0_0j7
  · exact n2318_0_0j8
  · exact n2318_0_0j9
  · exact n2318_0_0j10
private theorem n2319_0_0j0 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t0
private theorem n2319_0_0j1 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t1
private theorem n2319_0_0j2 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t2
private theorem n2319_0_0j3 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t3
private theorem n2319_0_0j5 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t5
private theorem n2319_0_0j6 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2319_0_0v (fun _ => activeSpan123) n2319_0_0t6
private theorem n2319_0_0j7 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t7
private theorem n2319_0_0j8 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t8
private theorem n2319_0_0j9 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2319_0_0v (by simp) n2319_0_0t9
private theorem n2319_0_0j4 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2319_valid endpointValue2320_valid endpointPass2319_4
private theorem n2319_0_0j10 : SpanFeatureComponent (atomOwner ⟨2319,by decide⟩) 123 (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) (⟨16214311,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2319_valid endpointValue2320_valid endpointPass2319_10
theorem atomReplay2319 : Numerics.SpanFeatureBounds (atomOwner ⟨2319,by decide⟩) (atomSpan ⟨2319,by decide⟩) (atomLeft ⟨2319,by decide⟩) (atomRight ⟨2319,by decide⟩) := by
  have hs : atomSpan ⟨2319,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2319,by decide⟩ = (⟨28017921709,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2319,by decide⟩ = (⟨16214311,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2319_0_0j0
  · exact n2319_0_0j1
  · exact n2319_0_0j2
  · exact n2319_0_0j3
  · exact n2319_0_0j4
  · exact n2319_0_0j5
  · exact n2319_0_0j6
  · exact n2319_0_0j7
  · exact n2319_0_0j8
  · exact n2319_0_0j9
  · exact n2319_0_0j10
private theorem n2320_0_0j0 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t0
private theorem n2320_0_0j1 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t1
private theorem n2320_0_0j2 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t2
private theorem n2320_0_0j3 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t3
private theorem n2320_0_0j5 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t5
private theorem n2320_0_0j6 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2320_0_0v (fun _ => activeSpan123) n2320_0_0t6
private theorem n2320_0_0j7 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t7
private theorem n2320_0_0j8 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t8
private theorem n2320_0_0j9 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2320_0_0v (by simp) n2320_0_0t9
private theorem n2320_0_0j4 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2320_valid endpointValue2321_valid endpointPass2320_4
private theorem n2320_0_0j10 : SpanFeatureComponent (atomOwner ⟨2320,by decide⟩) 123 (⟨16214311,26214400,by decide,by decide⟩ : ℚ) (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2320_valid endpointValue2321_valid endpointPass2320_10
theorem atomReplay2320 : Numerics.SpanFeatureBounds (atomOwner ⟨2320,by decide⟩) (atomSpan ⟨2320,by decide⟩) (atomLeft ⟨2320,by decide⟩) (atomRight ⟨2320,by decide⟩) := by
  have hs : atomSpan ⟨2320,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2320,by decide⟩ = (⟨16214311,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2320,by decide⟩ = (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2320_0_0j0
  · exact n2320_0_0j1
  · exact n2320_0_0j2
  · exact n2320_0_0j3
  · exact n2320_0_0j4
  · exact n2320_0_0j5
  · exact n2320_0_0j6
  · exact n2320_0_0j7
  · exact n2320_0_0j8
  · exact n2320_0_0j9
  · exact n2320_0_0j10
private theorem n2321_0_0j0 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t0
private theorem n2321_0_0j1 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t1
private theorem n2321_0_0j2 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t2
private theorem n2321_0_0j3 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t3
private theorem n2321_0_0j5 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t5
private theorem n2321_0_0j6 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2321_0_0v (fun _ => activeSpan123) n2321_0_0t6
private theorem n2321_0_0j7 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t7
private theorem n2321_0_0j8 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t8
private theorem n2321_0_0j9 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2321_0_0v (by simp) n2321_0_0t9
private theorem n2321_0_0j4 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2321_valid endpointValue2322_valid endpointPass2321_4
private theorem n2321_0_0j10 : SpanFeatureComponent (atomOwner ⟨2321,by decide⟩) 123 (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2321_valid endpointValue2322_valid endpointPass2321_10
theorem atomReplay2321 : Numerics.SpanFeatureBounds (atomOwner ⟨2321,by decide⟩) (atomSpan ⟨2321,by decide⟩) (atomLeft ⟨2321,by decide⟩) (atomRight ⟨2321,by decide⟩) := by
  have hs : atomSpan ⟨2321,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2321,by decide⟩ = (⟨28018736459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2321,by decide⟩ = (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2321_0_0j0
  · exact n2321_0_0j1
  · exact n2321_0_0j2
  · exact n2321_0_0j3
  · exact n2321_0_0j4
  · exact n2321_0_0j5
  · exact n2321_0_0j6
  · exact n2321_0_0j7
  · exact n2321_0_0j8
  · exact n2321_0_0j9
  · exact n2321_0_0j10
private theorem n2322_0_0j0 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t0
private theorem n2322_0_0j1 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t1
private theorem n2322_0_0j2 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t2
private theorem n2322_0_0j3 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t3
private theorem n2322_0_0j5 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t5
private theorem n2322_0_0j6 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2322_0_0v (fun _ => activeSpan123) n2322_0_0t6
private theorem n2322_0_0j7 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t7
private theorem n2322_0_0j8 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t8
private theorem n2322_0_0j9 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2322_0_0v (by simp) n2322_0_0t9
private theorem n2322_0_0j4 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2322_valid endpointValue2323_valid endpointPass2322_4
private theorem n2322_0_0j10 : SpanFeatureComponent (atomOwner ⟨2322,by decide⟩) 123 (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2322_valid endpointValue2323_valid endpointPass2322_10
theorem atomReplay2322 : Numerics.SpanFeatureBounds (atomOwner ⟨2322,by decide⟩) (atomSpan ⟨2322,by decide⟩) (atomLeft ⟨2322,by decide⟩) (atomRight ⟨2322,by decide⟩) := by
  have hs : atomSpan ⟨2322,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2322,by decide⟩ = (⟨3502392857,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2322,by decide⟩ = (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2322_0_0j0
  · exact n2322_0_0j1
  · exact n2322_0_0j2
  · exact n2322_0_0j3
  · exact n2322_0_0j4
  · exact n2322_0_0j5
  · exact n2322_0_0j6
  · exact n2322_0_0j7
  · exact n2322_0_0j8
  · exact n2322_0_0j9
  · exact n2322_0_0j10
private theorem n2323_0_0j0 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t0
private theorem n2323_0_0j1 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t1
private theorem n2323_0_0j2 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t2
private theorem n2323_0_0j3 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t3
private theorem n2323_0_0j5 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t5
private theorem n2323_0_0j6 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2323_0_0v (fun _ => activeSpan123) n2323_0_0t6
private theorem n2323_0_0j7 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t7
private theorem n2323_0_0j8 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t8
private theorem n2323_0_0j9 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2323_0_0v (by simp) n2323_0_0t9
private theorem n2323_0_0j4 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2323_valid endpointValue2324_valid endpointPass2323_4
private theorem n2323_0_0j10 : SpanFeatureComponent (atomOwner ⟨2323,by decide⟩) 123 (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) (⟨6840809,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2323_valid endpointValue2324_valid endpointPass2323_10
theorem atomReplay2323 : Numerics.SpanFeatureBounds (atomOwner ⟨2323,by decide⟩) (atomSpan ⟨2323,by decide⟩) (atomLeft ⟨2323,by decide⟩) (atomRight ⟨2323,by decide⟩) := by
  have hs : atomSpan ⟨2323,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2323,by decide⟩ = (⟨1037761059,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2323,by decide⟩ = (⟨6840809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2323_0_0j0
  · exact n2323_0_0j1
  · exact n2323_0_0j2
  · exact n2323_0_0j3
  · exact n2323_0_0j4
  · exact n2323_0_0j5
  · exact n2323_0_0j6
  · exact n2323_0_0j7
  · exact n2323_0_0j8
  · exact n2323_0_0j9
  · exact n2323_0_0j10
private theorem n2324_0_0j0 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t0
private theorem n2324_0_0j1 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t1
private theorem n2324_0_0j2 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t2
private theorem n2324_0_0j3 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t3
private theorem n2324_0_0j5 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t5
private theorem n2324_0_0j6 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2324_0_0v (fun _ => activeSpan123) n2324_0_0t6
private theorem n2324_0_0j7 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t7
private theorem n2324_0_0j8 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t8
private theorem n2324_0_0j9 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2324_0_0v (by simp) n2324_0_0t9
private theorem n2324_0_0j4 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2324_valid endpointValue2325_valid endpointPass2324_4
private theorem n2324_0_0j10 : SpanFeatureComponent (atomOwner ⟨2324,by decide⟩) 123 (⟨6840809,11059200,by decide,by decide⟩ : ℚ) (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2324_valid endpointValue2325_valid endpointPass2324_10
theorem atomReplay2324 : Numerics.SpanFeatureBounds (atomOwner ⟨2324,by decide⟩) (atomSpan ⟨2324,by decide⟩) (atomLeft ⟨2324,by decide⟩) (atomRight ⟨2324,by decide⟩) := by
  have hs : atomSpan ⟨2324,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2324,by decide⟩ = (⟨6840809,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2324,by decide⟩ = (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2324_0_0j0
  · exact n2324_0_0j1
  · exact n2324_0_0j2
  · exact n2324_0_0j3
  · exact n2324_0_0j4
  · exact n2324_0_0j5
  · exact n2324_0_0j6
  · exact n2324_0_0j7
  · exact n2324_0_0j8
  · exact n2324_0_0j9
  · exact n2324_0_0j10
private theorem n2325_0_0j0 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t0
private theorem n2325_0_0j1 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t1
private theorem n2325_0_0j2 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t2
private theorem n2325_0_0j3 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t3
private theorem n2325_0_0j5 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t5
private theorem n2325_0_0j6 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2325_0_0v (fun _ => activeSpan123) n2325_0_0t6
private theorem n2325_0_0j7 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t7
private theorem n2325_0_0j8 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t8
private theorem n2325_0_0j9 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2325_0_0v (by simp) n2325_0_0t9
private theorem n2325_0_0j4 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2325_valid endpointValue2326_valid endpointPass2325_4
private theorem n2325_0_0j10 : SpanFeatureComponent (atomOwner ⟨2325,by decide⟩) 123 (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) (⟨129725749,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2325_valid endpointValue2326_valid endpointPass2325_10
theorem atomReplay2325 : Numerics.SpanFeatureBounds (atomOwner ⟨2325,by decide⟩) (atomSpan ⟨2325,by decide⟩) (atomLeft ⟨2325,by decide⟩) (atomRight ⟨2325,by decide⟩) := by
  have hs : atomSpan ⟨2325,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2325,by decide⟩ = (⟨28020358063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2325,by decide⟩ = (⟨129725749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2325_0_0j0
  · exact n2325_0_0j1
  · exact n2325_0_0j2
  · exact n2325_0_0j3
  · exact n2325_0_0j4
  · exact n2325_0_0j5
  · exact n2325_0_0j6
  · exact n2325_0_0j7
  · exact n2325_0_0j8
  · exact n2325_0_0j9
  · exact n2325_0_0j10
private theorem n2326_0_0j0 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t0
private theorem n2326_0_0j1 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t1
private theorem n2326_0_0j2 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t2
private theorem n2326_0_0j3 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t3
private theorem n2326_0_0j5 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t5
private theorem n2326_0_0j6 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2326_0_0v (fun _ => activeSpan123) n2326_0_0t6
private theorem n2326_0_0j7 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t7
private theorem n2326_0_0j8 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t8
private theorem n2326_0_0j9 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2326_0_0v (by simp) n2326_0_0t9
private theorem n2326_0_0j4 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2326_valid endpointValue2327_valid endpointPass2326_4
private theorem n2326_0_0j10 : SpanFeatureComponent (atomOwner ⟨2326,by decide⟩) 123 (⟨129725749,209715200,by decide,by decide⟩ : ℚ) (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2326_valid endpointValue2327_valid endpointPass2326_10
theorem atomReplay2326 : Numerics.SpanFeatureBounds (atomOwner ⟨2326,by decide⟩) (atomSpan ⟨2326,by decide⟩) (atomLeft ⟨2326,by decide⟩) (atomRight ⟨2326,by decide⟩) := by
  have hs : atomSpan ⟨2326,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2326,by decide⟩ = (⟨129725749,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2326,by decide⟩ = (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2326_0_0j0
  · exact n2326_0_0j1
  · exact n2326_0_0j2
  · exact n2326_0_0j3
  · exact n2326_0_0j4
  · exact n2326_0_0j5
  · exact n2326_0_0j6
  · exact n2326_0_0j7
  · exact n2326_0_0j8
  · exact n2326_0_0j9
  · exact n2326_0_0j10
private theorem n2327_0_0j0 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t0
private theorem n2327_0_0j1 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t1
private theorem n2327_0_0j2 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t2
private theorem n2327_0_0j3 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t3
private theorem n2327_0_0j5 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t5
private theorem n2327_0_0j6 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2327_0_0v (fun _ => activeSpan123) n2327_0_0t6
private theorem n2327_0_0j7 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t7
private theorem n2327_0_0j8 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t8
private theorem n2327_0_0j9 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2327_0_0v (by simp) n2327_0_0t9
private theorem n2327_0_0j4 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2327_valid endpointValue2328_valid endpointPass2327_4
private theorem n2327_0_0j10 : SpanFeatureComponent (atomOwner ⟨2327,by decide⟩) 123 (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) (⟨437836987,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2327_valid endpointValue2328_valid endpointPass2327_10
theorem atomReplay2327 : Numerics.SpanFeatureBounds (atomOwner ⟨2327,by decide⟩) (atomSpan ⟨2327,by decide⟩) (atomLeft ⟨2327,by decide⟩) (atomRight ⟨2327,by decide⟩) := by
  have hs : atomSpan ⟨2327,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2327,by decide⟩ = (⟨28021164821,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2327,by decide⟩ = (⟨437836987,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2327_0_0j0
  · exact n2327_0_0j1
  · exact n2327_0_0j2
  · exact n2327_0_0j3
  · exact n2327_0_0j4
  · exact n2327_0_0j5
  · exact n2327_0_0j6
  · exact n2327_0_0j7
  · exact n2327_0_0j8
  · exact n2327_0_0j9
  · exact n2327_0_0j10
private theorem n2328_0_0j0 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t0
private theorem n2328_0_0j1 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t1
private theorem n2328_0_0j2 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t2
private theorem n2328_0_0j3 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t3
private theorem n2328_0_0j5 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t5
private theorem n2328_0_0j6 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2328_0_0v (fun _ => activeSpan123) n2328_0_0t6
private theorem n2328_0_0j7 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t7
private theorem n2328_0_0j8 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t8
private theorem n2328_0_0j9 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2328_0_0v (by simp) n2328_0_0t9
private theorem n2328_0_0j4 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2328_valid endpointValue2329_valid endpointPass2328_4
private theorem n2328_0_0j10 : SpanFeatureComponent (atomOwner ⟨2328,by decide⟩) 123 (⟨437836987,707788800,by decide,by decide⟩ : ℚ) (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2328_valid endpointValue2329_valid endpointPass2328_10
theorem atomReplay2328 : Numerics.SpanFeatureBounds (atomOwner ⟨2328,by decide⟩) (atomSpan ⟨2328,by decide⟩) (atomLeft ⟨2328,by decide⟩) (atomRight ⟨2328,by decide⟩) := by
  have hs : atomSpan ⟨2328,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2328,by decide⟩ = (⟨437836987,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2328,by decide⟩ = (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2328_0_0j0
  · exact n2328_0_0j1
  · exact n2328_0_0j2
  · exact n2328_0_0j3
  · exact n2328_0_0j4
  · exact n2328_0_0j5
  · exact n2328_0_0j6
  · exact n2328_0_0j7
  · exact n2328_0_0j8
  · exact n2328_0_0j9
  · exact n2328_0_0j10
private theorem n2329_0_0j0 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t0
private theorem n2329_0_0j1 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t1
private theorem n2329_0_0j2 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t2
private theorem n2329_0_0j3 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t3
private theorem n2329_0_0j5 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t5
private theorem n2329_0_0j6 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2329_0_0v (fun _ => activeSpan123) n2329_0_0t6
private theorem n2329_0_0j7 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t7
private theorem n2329_0_0j8 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t8
private theorem n2329_0_0j9 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2329_0_0v (by simp) n2329_0_0t9
private theorem n2329_0_0j4 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2329_valid endpointValue2330_valid endpointPass2329_4
private theorem n2329_0_0j10 : SpanFeatureComponent (atomOwner ⟨2329,by decide⟩) 123 (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2329_valid endpointValue2330_valid endpointPass2329_10
theorem atomReplay2329 : Numerics.SpanFeatureBounds (atomOwner ⟨2329,by decide⟩) (atomSpan ⟨2329,by decide⟩) (atomLeft ⟨2329,by decide⟩) (atomRight ⟨2329,by decide⟩) := by
  have hs : atomSpan ⟨2329,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2329,by decide⟩ = (⟨1037850697,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2329,by decide⟩ = (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2329_0_0j0
  · exact n2329_0_0j1
  · exact n2329_0_0j2
  · exact n2329_0_0j3
  · exact n2329_0_0j4
  · exact n2329_0_0j5
  · exact n2329_0_0j6
  · exact n2329_0_0j7
  · exact n2329_0_0j8
  · exact n2329_0_0j9
  · exact n2329_0_0j10
private theorem n2330_0_0j0 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t0
private theorem n2330_0_0j1 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t1
private theorem n2330_0_0j2 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t2
private theorem n2330_0_0j3 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t3
private theorem n2330_0_0j5 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t5
private theorem n2330_0_0j6 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2330_0_0v (fun _ => activeSpan123) n2330_0_0t6
private theorem n2330_0_0j7 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t7
private theorem n2330_0_0j8 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t8
private theorem n2330_0_0j9 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2330_0_0v (by simp) n2330_0_0t9
private theorem n2330_0_0j4 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2330_valid endpointValue2331_valid endpointPass2330_4
private theorem n2330_0_0j10 : SpanFeatureComponent (atomOwner ⟨2330,by decide⟩) 123 (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2330_valid endpointValue2331_valid endpointPass2330_10
theorem atomReplay2330 : Numerics.SpanFeatureBounds (atomOwner ⟨2330,by decide⟩) (atomSpan ⟨2330,by decide⟩) (atomLeft ⟨2330,by decide⟩) (atomRight ⟨2330,by decide⟩) := by
  have hs : atomSpan ⟨2330,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2330,by decide⟩ = (⟨3502796221,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2330,by decide⟩ = (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2330_0_0j0
  · exact n2330_0_0j1
  · exact n2330_0_0j2
  · exact n2330_0_0j3
  · exact n2330_0_0j4
  · exact n2330_0_0j5
  · exact n2330_0_0j6
  · exact n2330_0_0j7
  · exact n2330_0_0j8
  · exact n2330_0_0j9
  · exact n2330_0_0j10
private theorem n2331_0_0j0 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t0
private theorem n2331_0_0j1 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t1
private theorem n2331_0_0j2 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t2
private theorem n2331_0_0j3 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t3
private theorem n2331_0_0j5 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t5
private theorem n2331_0_0j6 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2331_0_0v (fun _ => activeSpan123) n2331_0_0t6
private theorem n2331_0_0j7 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t7
private theorem n2331_0_0j8 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t8
private theorem n2331_0_0j9 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2331_0_0v (by simp) n2331_0_0t9
private theorem n2331_0_0j4 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2331_valid endpointValue2332_valid endpointPass2331_4
private theorem n2331_0_0j10 : SpanFeatureComponent (atomOwner ⟨2331,by decide⟩) 123 (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) (⟨2027139,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2331_valid endpointValue2332_valid endpointPass2331_10
theorem atomReplay2331 : Numerics.SpanFeatureBounds (atomOwner ⟨2331,by decide⟩) (atomSpan ⟨2331,by decide⟩) (atomLeft ⟨2331,by decide⟩) (atomRight ⟨2331,by decide⟩) := by
  have hs : atomSpan ⟨2331,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2331,by decide⟩ = (⟨28022770009,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2331,by decide⟩ = (⟨2027139,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2331_0_0j0
  · exact n2331_0_0j1
  · exact n2331_0_0j2
  · exact n2331_0_0j3
  · exact n2331_0_0j4
  · exact n2331_0_0j5
  · exact n2331_0_0j6
  · exact n2331_0_0j7
  · exact n2331_0_0j8
  · exact n2331_0_0j9
  · exact n2331_0_0j10
private theorem n2332_0_0j0 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t0
private theorem n2332_0_0j1 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t1
private theorem n2332_0_0j2 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t2
private theorem n2332_0_0j3 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t3
private theorem n2332_0_0j5 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t5
private theorem n2332_0_0j6 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2332_0_0v (fun _ => activeSpan123) n2332_0_0t6
private theorem n2332_0_0j7 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t7
private theorem n2332_0_0j8 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t8
private theorem n2332_0_0j9 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2332_0_0v (by simp) n2332_0_0t9
private theorem n2332_0_0j4 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2332_valid endpointValue2333_valid endpointPass2332_4
private theorem n2332_0_0j10 : SpanFeatureComponent (atomOwner ⟨2332,by decide⟩) 123 (⟨2027139,3276800,by decide,by decide⟩ : ℚ) (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2332_valid endpointValue2333_valid endpointPass2332_10
theorem atomReplay2332 : Numerics.SpanFeatureBounds (atomOwner ⟨2332,by decide⟩) (atomSpan ⟨2332,by decide⟩) (atomLeft ⟨2332,by decide⟩) (atomRight ⟨2332,by decide⟩) := by
  have hs : atomSpan ⟨2332,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2332,by decide⟩ = (⟨2027139,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2332,by decide⟩ = (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2332_0_0j0
  · exact n2332_0_0j1
  · exact n2332_0_0j2
  · exact n2332_0_0j3
  · exact n2332_0_0j4
  · exact n2332_0_0j5
  · exact n2332_0_0j6
  · exact n2332_0_0j7
  · exact n2332_0_0j8
  · exact n2332_0_0j9
  · exact n2332_0_0j10
private theorem n2333_0_0j0 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t0
private theorem n2333_0_0j1 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t1
private theorem n2333_0_0j2 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t2
private theorem n2333_0_0j3 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t3
private theorem n2333_0_0j5 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t5
private theorem n2333_0_0j6 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2333_0_0v (fun _ => activeSpan123) n2333_0_0t6
private theorem n2333_0_0j7 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t7
private theorem n2333_0_0j8 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t8
private theorem n2333_0_0j9 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2333_0_0v (by simp) n2333_0_0t9
private theorem n2333_0_0j4 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2333_valid endpointValue2334_valid endpointPass2333_4
private theorem n2333_0_0j10 : SpanFeatureComponent (atomOwner ⟨2333,by decide⟩) 123 (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2333_valid endpointValue2334_valid endpointPass2333_10
theorem atomReplay2333 : Numerics.SpanFeatureBounds (atomOwner ⟨2333,by decide⟩) (atomSpan ⟨2333,by decide⟩) (atomLeft ⟨2333,by decide⟩) (atomRight ⟨2333,by decide⟩) := by
  have hs : atomSpan ⟨2333,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2333,by decide⟩ = (⟨28023568343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2333,by decide⟩ = (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2333_0_0j0
  · exact n2333_0_0j1
  · exact n2333_0_0j2
  · exact n2333_0_0j3
  · exact n2333_0_0j4
  · exact n2333_0_0j5
  · exact n2333_0_0j6
  · exact n2333_0_0j7
  · exact n2333_0_0j8
  · exact n2333_0_0j9
  · exact n2333_0_0j10
private theorem n2334_0_0j0 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t0
private theorem n2334_0_0j1 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t1
private theorem n2334_0_0j2 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t2
private theorem n2334_0_0j3 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t3
private theorem n2334_0_0j5 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t5
private theorem n2334_0_0j6 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2334_0_0v (fun _ => activeSpan123) n2334_0_0t6
private theorem n2334_0_0j7 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t7
private theorem n2334_0_0j8 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t8
private theorem n2334_0_0j9 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2334_0_0v (by simp) n2334_0_0t9
private theorem n2334_0_0j4 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2334_valid endpointValue2335_valid endpointPass2334_4
private theorem n2334_0_0j10 : SpanFeatureComponent (atomOwner ⟨2334,by decide⟩) 123 (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2334_valid endpointValue2335_valid endpointPass2334_10
theorem atomReplay2334 : Numerics.SpanFeatureBounds (atomOwner ⟨2334,by decide⟩) (atomSpan ⟨2334,by decide⟩) (atomLeft ⟨2334,by decide⟩) (atomRight ⟨2334,by decide⟩) := by
  have hs : atomSpan ⟨2334,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2334,by decide⟩ = (⟨3502995803,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2334,by decide⟩ = (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2334_0_0j0
  · exact n2334_0_0j1
  · exact n2334_0_0j2
  · exact n2334_0_0j3
  · exact n2334_0_0j4
  · exact n2334_0_0j5
  · exact n2334_0_0j6
  · exact n2334_0_0j7
  · exact n2334_0_0j8
  · exact n2334_0_0j9
  · exact n2334_0_0j10
private theorem n2335_0_0j0 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t0
private theorem n2335_0_0j1 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t1
private theorem n2335_0_0j2 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t2
private theorem n2335_0_0j3 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t3
private theorem n2335_0_0j5 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t5
private theorem n2335_0_0j6 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2335_0_0v (fun _ => activeSpan123) n2335_0_0t6
private theorem n2335_0_0j7 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t7
private theorem n2335_0_0j8 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t8
private theorem n2335_0_0j9 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2335_0_0v (by simp) n2335_0_0t9
private theorem n2335_0_0j4 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2335_valid endpointValue2336_valid endpointPass2335_4
private theorem n2335_0_0j10 : SpanFeatureComponent (atomOwner ⟨2335,by decide⟩) 123 (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) (⟨437886881,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2335_valid endpointValue2336_valid endpointPass2335_10
theorem atomReplay2335 : Numerics.SpanFeatureBounds (atomOwner ⟨2335,by decide⟩) (atomSpan ⟨2335,by decide⟩) (atomLeft ⟨2335,by decide⟩) (atomRight ⟨2335,by decide⟩) := by
  have hs : atomSpan ⟨2335,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2335,by decide⟩ = (⟨1037939399,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2335,by decide⟩ = (⟨437886881,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2335_0_0j0
  · exact n2335_0_0j1
  · exact n2335_0_0j2
  · exact n2335_0_0j3
  · exact n2335_0_0j4
  · exact n2335_0_0j5
  · exact n2335_0_0j6
  · exact n2335_0_0j7
  · exact n2335_0_0j8
  · exact n2335_0_0j9
  · exact n2335_0_0j10

theorem replayPart72 : CoversIndices AtomReplayed 2304 2336 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2304 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2304
  · intro h
    exact atomReplay2305
  · intro h
    exact atomReplay2306
  · intro h
    exact atomReplay2307
  · intro h
    exact atomReplay2308
  · intro h
    exact atomReplay2309
  · intro h
    exact atomReplay2310
  · intro h
    exact atomReplay2311
  · intro h
    exact atomReplay2312
  · intro h
    exact atomReplay2313
  · intro h
    exact atomReplay2314
  · intro h
    exact atomReplay2315
  · intro h
    exact atomReplay2316
  · intro h
    exact atomReplay2317
  · intro h
    exact atomReplay2318
  · intro h
    exact atomReplay2319
  · intro h
    exact atomReplay2320
  · intro h
    exact atomReplay2321
  · intro h
    exact atomReplay2322
  · intro h
    exact atomReplay2323
  · intro h
    exact atomReplay2324
  · intro h
    exact atomReplay2325
  · intro h
    exact atomReplay2326
  · intro h
    exact atomReplay2327
  · intro h
    exact atomReplay2328
  · intro h
    exact atomReplay2329
  · intro h
    exact atomReplay2330
  · intro h
    exact atomReplay2331
  · intro h
    exact atomReplay2332
  · intro h
    exact atomReplay2333
  · intro h
    exact atomReplay2334
  · intro h
    exact atomReplay2335
end Frankl.CertificateFeature
