import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part066
import Frankl.CertificateFeatureReplay.Part064
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n2112_0_0j0 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t0
private theorem n2112_0_0j1 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t1
private theorem n2112_0_0j2 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t2
private theorem n2112_0_0j3 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t3
private theorem n2112_0_0j5 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t5
private theorem n2112_0_0j6 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2112_0_0v (fun _ => activeSpan123) n2112_0_0t6
private theorem n2112_0_0j7 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t7
private theorem n2112_0_0j8 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t8
private theorem n2112_0_0j9 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2112_0_0v (by simp) n2112_0_0t9
private theorem n2112_0_0j4 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2112_valid endpointValue2113_valid endpointPass2112_4
private theorem n2112_0_0j10 : SpanFeatureComponent (atomOwner ⟨2112,by decide⟩) 123 (⟨436384009,707788800,by decide,by decide⟩ : ℚ) (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2112_valid endpointValue2113_valid endpointPass2112_10
theorem atomReplay2112 : Numerics.SpanFeatureBounds (atomOwner ⟨2112,by decide⟩) (atomSpan ⟨2112,by decide⟩) (atomLeft ⟨2112,by decide⟩) (atomRight ⟨2112,by decide⟩) := by
  have hs : atomSpan ⟨2112,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2112,by decide⟩ = (⟨436384009,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2112,by decide⟩ = (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2112_0_0j0
  · exact n2112_0_0j1
  · exact n2112_0_0j2
  · exact n2112_0_0j3
  · exact n2112_0_0j4
  · exact n2112_0_0j5
  · exact n2112_0_0j6
  · exact n2112_0_0j7
  · exact n2112_0_0j8
  · exact n2112_0_0j9
  · exact n2112_0_0j10
private theorem n2113_0_0j0 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t0
private theorem n2113_0_0j1 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t1
private theorem n2113_0_0j2 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t2
private theorem n2113_0_0j3 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t3
private theorem n2113_0_0j5 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t5
private theorem n2113_0_0j6 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2113_0_0v (fun _ => activeSpan123) n2113_0_0t6
private theorem n2113_0_0j7 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t7
private theorem n2113_0_0j8 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t8
private theorem n2113_0_0j9 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2113_0_0v (by simp) n2113_0_0t9
private theorem n2113_0_0j4 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2113_valid endpointValue2114_valid endpointPass2113_4
private theorem n2113_0_0j10 : SpanFeatureComponent (atomOwner ⟨2113,by decide⟩) 123 (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2113_valid endpointValue2114_valid endpointPass2113_10
theorem atomReplay2113 : Numerics.SpanFeatureBounds (atomOwner ⟨2113,by decide⟩) (atomSpan ⟨2113,by decide⟩) (atomLeft ⟨2113,by decide⟩) (atomRight ⟨2113,by decide⟩) := by
  have hs : atomSpan ⟨2113,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2113,by decide⟩ = (⟨1034407009,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2113,by decide⟩ = (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2113_0_0j0
  · exact n2113_0_0j1
  · exact n2113_0_0j2
  · exact n2113_0_0j3
  · exact n2113_0_0j4
  · exact n2113_0_0j5
  · exact n2113_0_0j6
  · exact n2113_0_0j7
  · exact n2113_0_0j8
  · exact n2113_0_0j9
  · exact n2113_0_0j10
private theorem n2114_0_0j0 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t0
private theorem n2114_0_0j1 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t1
private theorem n2114_0_0j2 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t2
private theorem n2114_0_0j3 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t3
private theorem n2114_0_0j5 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t5
private theorem n2114_0_0j6 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2114_0_0v (fun _ => activeSpan123) n2114_0_0t6
private theorem n2114_0_0j7 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t7
private theorem n2114_0_0j8 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t8
private theorem n2114_0_0j9 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2114_0_0v (by simp) n2114_0_0t9
private theorem n2114_0_0j4 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2114_valid endpointValue2115_valid endpointPass2114_4
private theorem n2114_0_0j10 : SpanFeatureComponent (atomOwner ⟨2114,by decide⟩) 123 (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2114_valid endpointValue2115_valid endpointPass2114_10
theorem atomReplay2114 : Numerics.SpanFeatureBounds (atomOwner ⟨2114,by decide⟩) (atomSpan ⟨2114,by decide⟩) (atomLeft ⟨2114,by decide⟩) (atomRight ⟨2114,by decide⟩) := by
  have hs : atomSpan ⟨2114,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2114,by decide⟩ = (⟨3491175313,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2114,by decide⟩ = (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2114_0_0j0
  · exact n2114_0_0j1
  · exact n2114_0_0j2
  · exact n2114_0_0j3
  · exact n2114_0_0j4
  · exact n2114_0_0j5
  · exact n2114_0_0j6
  · exact n2114_0_0j7
  · exact n2114_0_0j8
  · exact n2114_0_0j9
  · exact n2114_0_0j10
private theorem n2115_0_0j0 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t0
private theorem n2115_0_0j1 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t1
private theorem n2115_0_0j2 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t2
private theorem n2115_0_0j3 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t3
private theorem n2115_0_0j5 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t5
private theorem n2115_0_0j6 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2115_0_0v (fun _ => activeSpan123) n2115_0_0t6
private theorem n2115_0_0j7 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t7
private theorem n2115_0_0j8 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t8
private theorem n2115_0_0j9 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2115_0_0v (by simp) n2115_0_0t9
private theorem n2115_0_0j4 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2115_valid endpointValue2116_valid endpointPass2115_4
private theorem n2115_0_0j10 : SpanFeatureComponent (atomOwner ⟨2115,by decide⟩) 123 (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) (⟨31569,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2115_valid endpointValue2116_valid endpointPass2115_10
theorem atomReplay2115 : Numerics.SpanFeatureBounds (atomOwner ⟨2115,by decide⟩) (atomSpan ⟨2115,by decide⟩) (atomLeft ⟨2115,by decide⟩) (atomRight ⟨2115,by decide⟩) := by
  have hs : atomSpan ⟨2115,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2115,by decide⟩ = (⟨27929816353,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2115,by decide⟩ = (⟨31569,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2115_0_0j0
  · exact n2115_0_0j1
  · exact n2115_0_0j2
  · exact n2115_0_0j3
  · exact n2115_0_0j4
  · exact n2115_0_0j5
  · exact n2115_0_0j6
  · exact n2115_0_0j7
  · exact n2115_0_0j8
  · exact n2115_0_0j9
  · exact n2115_0_0j10
private theorem n2116_0_0j0 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t0
private theorem n2116_0_0j1 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t1
private theorem n2116_0_0j2 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t2
private theorem n2116_0_0j3 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t3
private theorem n2116_0_0j5 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t5
private theorem n2116_0_0j6 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2116_0_0v (fun _ => activeSpan123) n2116_0_0t6
private theorem n2116_0_0j7 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t7
private theorem n2116_0_0j8 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t8
private theorem n2116_0_0j9 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2116_0_0v (by simp) n2116_0_0t9
private theorem n2116_0_0j4 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2116_valid endpointValue2117_valid endpointPass2116_4
private theorem n2116_0_0j10 : SpanFeatureComponent (atomOwner ⟨2116,by decide⟩) 123 (⟨31569,51200,by decide,by decide⟩ : ℚ) (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2116_valid endpointValue2117_valid endpointPass2116_10
theorem atomReplay2116 : Numerics.SpanFeatureBounds (atomOwner ⟨2116,by decide⟩) (atomSpan ⟨2116,by decide⟩) (atomLeft ⟨2116,by decide⟩) (atomRight ⟨2116,by decide⟩) := by
  have hs : atomSpan ⟨2116,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2116,by decide⟩ = (⟨31569,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2116,by decide⟩ = (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2116_0_0j0
  · exact n2116_0_0j1
  · exact n2116_0_0j2
  · exact n2116_0_0j3
  · exact n2116_0_0j4
  · exact n2116_0_0j5
  · exact n2116_0_0j6
  · exact n2116_0_0j7
  · exact n2116_0_0j8
  · exact n2116_0_0j9
  · exact n2116_0_0j10
private theorem n2117_0_0j0 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t0
private theorem n2117_0_0j1 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t1
private theorem n2117_0_0j2 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t2
private theorem n2117_0_0j3 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t3
private theorem n2117_0_0j5 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t5
private theorem n2117_0_0j6 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2117_0_0v (fun _ => activeSpan123) n2117_0_0t6
private theorem n2117_0_0j7 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t7
private theorem n2117_0_0j8 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t8
private theorem n2117_0_0j9 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2117_0_0v (by simp) n2117_0_0t9
private theorem n2117_0_0j4 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2117_valid endpointValue2118_valid endpointPass2117_4
private theorem n2117_0_0j10 : SpanFeatureComponent (atomOwner ⟨2117,by decide⟩) 123 (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2117_valid endpointValue2118_valid endpointPass2117_10
theorem atomReplay2117 : Numerics.SpanFeatureBounds (atomOwner ⟨2117,by decide⟩) (atomSpan ⟨2117,by decide⟩) (atomLeft ⟨2117,by decide⟩) (atomRight ⟨2117,by decide⟩) := by
  have hs : atomSpan ⟨2117,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2117,by decide⟩ = (⟨27930645791,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2117,by decide⟩ = (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2117_0_0j0
  · exact n2117_0_0j1
  · exact n2117_0_0j2
  · exact n2117_0_0j3
  · exact n2117_0_0j4
  · exact n2117_0_0j5
  · exact n2117_0_0j6
  · exact n2117_0_0j7
  · exact n2117_0_0j8
  · exact n2117_0_0j9
  · exact n2117_0_0j10
private theorem n2118_0_0j0 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t0
private theorem n2118_0_0j1 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t1
private theorem n2118_0_0j2 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t2
private theorem n2118_0_0j3 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t3
private theorem n2118_0_0j5 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t5
private theorem n2118_0_0j6 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2118_0_0v (fun _ => activeSpan123) n2118_0_0t6
private theorem n2118_0_0j7 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t7
private theorem n2118_0_0j8 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t8
private theorem n2118_0_0j9 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2118_0_0v (by simp) n2118_0_0t9
private theorem n2118_0_0j4 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2118_valid endpointValue2119_valid endpointPass2118_4
private theorem n2118_0_0j10 : SpanFeatureComponent (atomOwner ⟨2118,by decide⟩) 123 (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2118_valid endpointValue2119_valid endpointPass2118_10
theorem atomReplay2118 : Numerics.SpanFeatureBounds (atomOwner ⟨2118,by decide⟩) (atomSpan ⟨2118,by decide⟩) (atomLeft ⟨2118,by decide⟩) (atomRight ⟨2118,by decide⟩) := by
  have hs : atomSpan ⟨2118,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2118,by decide⟩ = (⟨3491382671,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2118,by decide⟩ = (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2118_0_0j0
  · exact n2118_0_0j1
  · exact n2118_0_0j2
  · exact n2118_0_0j3
  · exact n2118_0_0j4
  · exact n2118_0_0j5
  · exact n2118_0_0j6
  · exact n2118_0_0j7
  · exact n2118_0_0j8
  · exact n2118_0_0j9
  · exact n2118_0_0j10
private theorem n2119_0_0j0 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t0
private theorem n2119_0_0j1 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t1
private theorem n2119_0_0j2 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t2
private theorem n2119_0_0j3 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t3
private theorem n2119_0_0j5 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t5
private theorem n2119_0_0j6 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2119_0_0v (fun _ => activeSpan123) n2119_0_0t6
private theorem n2119_0_0j7 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t7
private theorem n2119_0_0j8 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t8
private theorem n2119_0_0j9 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2119_0_0v (by simp) n2119_0_0t9
private theorem n2119_0_0j4 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2119_valid endpointValue2120_valid endpointPass2119_4
private theorem n2119_0_0j10 : SpanFeatureComponent (atomOwner ⟨2119,by decide⟩) 123 (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) (⟨436435847,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2119_valid endpointValue2120_valid endpointPass2119_10
theorem atomReplay2119 : Numerics.SpanFeatureBounds (atomOwner ⟨2119,by decide⟩) (atomSpan ⟨2119,by decide⟩) (atomLeft ⟨2119,by decide⟩) (atomRight ⟨2119,by decide⟩) := by
  have hs : atomSpan ⟨2119,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2119,by decide⟩ = (⟨1034499167,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2119,by decide⟩ = (⟨436435847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2119_0_0j0
  · exact n2119_0_0j1
  · exact n2119_0_0j2
  · exact n2119_0_0j3
  · exact n2119_0_0j4
  · exact n2119_0_0j5
  · exact n2119_0_0j6
  · exact n2119_0_0j7
  · exact n2119_0_0j8
  · exact n2119_0_0j9
  · exact n2119_0_0j10
private theorem n2120_0_0j0 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t0
private theorem n2120_0_0j1 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t1
private theorem n2120_0_0j2 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t2
private theorem n2120_0_0j3 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t3
private theorem n2120_0_0j5 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t5
private theorem n2120_0_0j6 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2120_0_0v (fun _ => activeSpan123) n2120_0_0t6
private theorem n2120_0_0j7 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t7
private theorem n2120_0_0j8 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t8
private theorem n2120_0_0j9 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2120_0_0v (by simp) n2120_0_0t9
private theorem n2120_0_0j4 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2120_valid endpointValue2121_valid endpointPass2120_4
private theorem n2120_0_0j10 : SpanFeatureComponent (atomOwner ⟨2120,by decide⟩) 123 (⟨436435847,707788800,by decide,by decide⟩ : ℚ) (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2120_valid endpointValue2121_valid endpointPass2120_10
theorem atomReplay2120 : Numerics.SpanFeatureBounds (atomOwner ⟨2120,by decide⟩) (atomSpan ⟨2120,by decide⟩) (atomLeft ⟨2120,by decide⟩) (atomRight ⟨2120,by decide⟩) := by
  have hs : atomSpan ⟨2120,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2120,by decide⟩ = (⟨436435847,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2120,by decide⟩ = (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2120_0_0j0
  · exact n2120_0_0j1
  · exact n2120_0_0j2
  · exact n2120_0_0j3
  · exact n2120_0_0j4
  · exact n2120_0_0j5
  · exact n2120_0_0j6
  · exact n2120_0_0j7
  · exact n2120_0_0j8
  · exact n2120_0_0j9
  · exact n2120_0_0j10
private theorem n2121_0_0j0 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t0
private theorem n2121_0_0j1 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t1
private theorem n2121_0_0j2 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t2
private theorem n2121_0_0j3 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t3
private theorem n2121_0_0j5 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t5
private theorem n2121_0_0j6 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2121_0_0v (fun _ => activeSpan123) n2121_0_0t6
private theorem n2121_0_0j7 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t7
private theorem n2121_0_0j8 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t8
private theorem n2121_0_0j9 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2121_0_0v (by simp) n2121_0_0t9
private theorem n2121_0_0j4 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2121_valid endpointValue2122_valid endpointPass2121_4
private theorem n2121_0_0j10 : SpanFeatureComponent (atomOwner ⟨2121,by decide⟩) 123 (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) (⟨129318191,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2121_valid endpointValue2122_valid endpointPass2121_10
theorem atomReplay2121 : Numerics.SpanFeatureBounds (atomOwner ⟨2121,by decide⟩) (atomSpan ⟨2121,by decide⟩) (atomLeft ⟨2121,by decide⟩) (atomRight ⟨2121,by decide⟩) := by
  have hs : atomSpan ⟨2121,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2121,by decide⟩ = (⟨27932311459,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2121,by decide⟩ = (⟨129318191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2121_0_0j0
  · exact n2121_0_0j1
  · exact n2121_0_0j2
  · exact n2121_0_0j3
  · exact n2121_0_0j4
  · exact n2121_0_0j5
  · exact n2121_0_0j6
  · exact n2121_0_0j7
  · exact n2121_0_0j8
  · exact n2121_0_0j9
  · exact n2121_0_0j10
private theorem n2122_0_0j0 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t0
private theorem n2122_0_0j1 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t1
private theorem n2122_0_0j2 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t2
private theorem n2122_0_0j3 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t3
private theorem n2122_0_0j5 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t5
private theorem n2122_0_0j6 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2122_0_0v (fun _ => activeSpan123) n2122_0_0t6
private theorem n2122_0_0j7 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t7
private theorem n2122_0_0j8 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t8
private theorem n2122_0_0j9 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2122_0_0v (by simp) n2122_0_0t9
private theorem n2122_0_0j4 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2122_valid endpointValue2123_valid endpointPass2122_4
private theorem n2122_0_0j10 : SpanFeatureComponent (atomOwner ⟨2122,by decide⟩) 123 (⟨129318191,209715200,by decide,by decide⟩ : ℚ) (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2122_valid endpointValue2123_valid endpointPass2122_10
theorem atomReplay2122 : Numerics.SpanFeatureBounds (atomOwner ⟨2122,by decide⟩) (atomSpan ⟨2122,by decide⟩) (atomLeft ⟨2122,by decide⟩) (atomRight ⟨2122,by decide⟩) := by
  have hs : atomSpan ⟨2122,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2122,by decide⟩ = (⟨129318191,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2122,by decide⟩ = (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2122_0_0j0
  · exact n2122_0_0j1
  · exact n2122_0_0j2
  · exact n2122_0_0j3
  · exact n2122_0_0j4
  · exact n2122_0_0j5
  · exact n2122_0_0j6
  · exact n2122_0_0j7
  · exact n2122_0_0j8
  · exact n2122_0_0j9
  · exact n2122_0_0j10
private theorem n2123_0_0j0 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t0
private theorem n2123_0_0j1 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t1
private theorem n2123_0_0j2 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t2
private theorem n2123_0_0j3 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t3
private theorem n2123_0_0j5 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t5
private theorem n2123_0_0j6 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2123_0_0v (fun _ => activeSpan123) n2123_0_0t6
private theorem n2123_0_0j7 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t7
private theorem n2123_0_0j8 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t8
private theorem n2123_0_0j9 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2123_0_0v (by simp) n2123_0_0t9
private theorem n2123_0_0j4 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2123_valid endpointValue2124_valid endpointPass2123_4
private theorem n2123_0_0j10 : SpanFeatureComponent (atomOwner ⟨2123,by decide⟩) 123 (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) (⟨54557747,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2123_valid endpointValue2124_valid endpointPass2123_10
theorem atomReplay2123 : Numerics.SpanFeatureBounds (atomOwner ⟨2123,by decide⟩) (atomSpan ⟨2123,by decide⟩) (atomLeft ⟨2123,by decide⟩) (atomRight ⟨2123,by decide⟩) := by
  have hs : atomSpan ⟨2123,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2123,by decide⟩ = (⟨27933147593,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2123,by decide⟩ = (⟨54557747,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2123_0_0j0
  · exact n2123_0_0j1
  · exact n2123_0_0j2
  · exact n2123_0_0j3
  · exact n2123_0_0j4
  · exact n2123_0_0j5
  · exact n2123_0_0j6
  · exact n2123_0_0j7
  · exact n2123_0_0j8
  · exact n2123_0_0j9
  · exact n2123_0_0j10
private theorem n2124_0_0j0 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t0
private theorem n2124_0_0j1 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t1
private theorem n2124_0_0j2 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t2
private theorem n2124_0_0j3 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t3
private theorem n2124_0_0j5 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t5
private theorem n2124_0_0j6 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2124_0_0v (fun _ => activeSpan123) n2124_0_0t6
private theorem n2124_0_0j7 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t7
private theorem n2124_0_0j8 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t8
private theorem n2124_0_0j9 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2124_0_0v (by simp) n2124_0_0t9
private theorem n2124_0_0j4 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2124_valid endpointValue2125_valid endpointPass2124_4
private theorem n2124_0_0j10 : SpanFeatureComponent (atomOwner ⟨2124,by decide⟩) 123 (⟨54557747,88473600,by decide,by decide⟩ : ℚ) (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2124_valid endpointValue2125_valid endpointPass2124_10
theorem atomReplay2124 : Numerics.SpanFeatureBounds (atomOwner ⟨2124,by decide⟩) (atomSpan ⟨2124,by decide⟩) (atomLeft ⟨2124,by decide⟩) (atomRight ⟨2124,by decide⟩) := by
  have hs : atomSpan ⟨2124,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2124,by decide⟩ = (⟨54557747,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2124,by decide⟩ = (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2124_0_0j0
  · exact n2124_0_0j1
  · exact n2124_0_0j2
  · exact n2124_0_0j3
  · exact n2124_0_0j4
  · exact n2124_0_0j5
  · exact n2124_0_0j6
  · exact n2124_0_0j7
  · exact n2124_0_0j8
  · exact n2124_0_0j9
  · exact n2124_0_0j10
private theorem n2125_0_0j0 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t0
private theorem n2125_0_0j1 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t1
private theorem n2125_0_0j2 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t2
private theorem n2125_0_0j3 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t3
private theorem n2125_0_0j5 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t5
private theorem n2125_0_0j6 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2125_0_0v (fun _ => activeSpan123) n2125_0_0t6
private theorem n2125_0_0j7 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t7
private theorem n2125_0_0j8 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t8
private theorem n2125_0_0j9 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2125_0_0v (by simp) n2125_0_0t9
private theorem n2125_0_0j4 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2125_valid endpointValue2126_valid endpointPass2125_4
private theorem n2125_0_0j10 : SpanFeatureComponent (atomOwner ⟨2125,by decide⟩) 123 (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2125_valid endpointValue2126_valid endpointPass2125_10
theorem atomReplay2125 : Numerics.SpanFeatureBounds (atomOwner ⟨2125,by decide⟩) (atomSpan ⟨2125,by decide⟩) (atomLeft ⟨2125,by decide⟩) (atomRight ⟨2125,by decide⟩) := by
  have hs : atomSpan ⟨2125,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2125,by decide⟩ = (⟨1034592069,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2125,by decide⟩ = (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2125_0_0j0
  · exact n2125_0_0j1
  · exact n2125_0_0j2
  · exact n2125_0_0j3
  · exact n2125_0_0j4
  · exact n2125_0_0j5
  · exact n2125_0_0j6
  · exact n2125_0_0j7
  · exact n2125_0_0j8
  · exact n2125_0_0j9
  · exact n2125_0_0j10
private theorem n2126_0_0j0 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t0
private theorem n2126_0_0j1 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t1
private theorem n2126_0_0j2 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t2
private theorem n2126_0_0j3 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t3
private theorem n2126_0_0j5 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t5
private theorem n2126_0_0j6 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2126_0_0v (fun _ => activeSpan123) n2126_0_0t6
private theorem n2126_0_0j7 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t7
private theorem n2126_0_0j8 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t8
private theorem n2126_0_0j9 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2126_0_0v (by simp) n2126_0_0t9
private theorem n2126_0_0j4 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2126_valid endpointValue2127_valid endpointPass2126_4
private theorem n2126_0_0j10 : SpanFeatureComponent (atomOwner ⟨2126,by decide⟩) 123 (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2126_valid endpointValue2127_valid endpointPass2126_10
theorem atomReplay2126 : Numerics.SpanFeatureBounds (atomOwner ⟨2126,by decide⟩) (atomSpan ⟨2126,by decide⟩) (atomLeft ⟨2126,by decide⟩) (atomRight ⟨2126,by decide⟩) := by
  have hs : atomSpan ⟨2126,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2126,by decide⟩ = (⟨3491800723,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2126,by decide⟩ = (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2126_0_0j0
  · exact n2126_0_0j1
  · exact n2126_0_0j2
  · exact n2126_0_0j3
  · exact n2126_0_0j4
  · exact n2126_0_0j5
  · exact n2126_0_0j6
  · exact n2126_0_0j7
  · exact n2126_0_0j8
  · exact n2126_0_0j9
  · exact n2126_0_0j10
private theorem n2127_0_0j0 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t0
private theorem n2127_0_0j1 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t1
private theorem n2127_0_0j2 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t2
private theorem n2127_0_0j3 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t3
private theorem n2127_0_0j5 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t5
private theorem n2127_0_0j6 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2127_0_0v (fun _ => activeSpan123) n2127_0_0t6
private theorem n2127_0_0j7 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t7
private theorem n2127_0_0j8 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t8
private theorem n2127_0_0j9 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2127_0_0v (by simp) n2127_0_0t9
private theorem n2127_0_0j4 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2127_valid endpointValue2128_valid endpointPass2127_4
private theorem n2127_0_0j10 : SpanFeatureComponent (atomOwner ⟨2127,by decide⟩) 123 (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) (⟨16166231,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2127_valid endpointValue2128_valid endpointPass2127_10
theorem atomReplay2127 : Numerics.SpanFeatureBounds (atomOwner ⟨2127,by decide⟩) (atomSpan ⟨2127,by decide⟩) (atomLeft ⟨2127,by decide⟩) (atomRight ⟨2127,by decide⟩) := by
  have hs : atomSpan ⟨2127,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2127,by decide⟩ = (⟨27934826221,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2127,by decide⟩ = (⟨16166231,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2127_0_0j0
  · exact n2127_0_0j1
  · exact n2127_0_0j2
  · exact n2127_0_0j3
  · exact n2127_0_0j4
  · exact n2127_0_0j5
  · exact n2127_0_0j6
  · exact n2127_0_0j7
  · exact n2127_0_0j8
  · exact n2127_0_0j9
  · exact n2127_0_0j10
private theorem n2128_0_0j0 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t0
private theorem n2128_0_0j1 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t1
private theorem n2128_0_0j2 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t2
private theorem n2128_0_0j3 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t3
private theorem n2128_0_0j5 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t5
private theorem n2128_0_0j6 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2128_0_0v (fun _ => activeSpan123) n2128_0_0t6
private theorem n2128_0_0j7 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t7
private theorem n2128_0_0j8 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t8
private theorem n2128_0_0j9 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2128_0_0v (by simp) n2128_0_0t9
private theorem n2128_0_0j4 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2128_valid endpointValue2129_valid endpointPass2128_4
private theorem n2128_0_0j10 : SpanFeatureComponent (atomOwner ⟨2128,by decide⟩) 123 (⟨16166231,26214400,by decide,by decide⟩ : ℚ) (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2128_valid endpointValue2129_valid endpointPass2128_10
theorem atomReplay2128 : Numerics.SpanFeatureBounds (atomOwner ⟨2128,by decide⟩) (atomSpan ⟨2128,by decide⟩) (atomLeft ⟨2128,by decide⟩) (atomRight ⟨2128,by decide⟩) := by
  have hs : atomSpan ⟨2128,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2128,by decide⟩ = (⟨16166231,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2128,by decide⟩ = (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2128_0_0j0
  · exact n2128_0_0j1
  · exact n2128_0_0j2
  · exact n2128_0_0j3
  · exact n2128_0_0j4
  · exact n2128_0_0j5
  · exact n2128_0_0j6
  · exact n2128_0_0j7
  · exact n2128_0_0j8
  · exact n2128_0_0j9
  · exact n2128_0_0j10
private theorem n2129_0_0j0 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t0
private theorem n2129_0_0j1 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t1
private theorem n2129_0_0j2 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t2
private theorem n2129_0_0j3 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t3
private theorem n2129_0_0j5 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t5
private theorem n2129_0_0j6 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2129_0_0v (fun _ => activeSpan123) n2129_0_0t6
private theorem n2129_0_0j7 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t7
private theorem n2129_0_0j8 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t8
private theorem n2129_0_0j9 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2129_0_0v (by simp) n2129_0_0t9
private theorem n2129_0_0j4 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2129_valid endpointValue2130_valid endpointPass2129_4
private theorem n2129_0_0j10 : SpanFeatureComponent (atomOwner ⟨2129,by decide⟩) 123 (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2129_valid endpointValue2130_valid endpointPass2129_10
theorem atomReplay2129 : Numerics.SpanFeatureBounds (atomOwner ⟨2129,by decide⟩) (atomSpan ⟨2129,by decide⟩) (atomLeft ⟨2129,by decide⟩) (atomRight ⟨2129,by decide⟩) := by
  have hs : atomSpan ⟨2129,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2129,by decide⟩ = (⟨27935668619,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2129,by decide⟩ = (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2129_0_0j0
  · exact n2129_0_0j1
  · exact n2129_0_0j2
  · exact n2129_0_0j3
  · exact n2129_0_0j4
  · exact n2129_0_0j5
  · exact n2129_0_0j6
  · exact n2129_0_0j7
  · exact n2129_0_0j8
  · exact n2129_0_0j9
  · exact n2129_0_0j10
private theorem n2130_0_0j0 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t0
private theorem n2130_0_0j1 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t1
private theorem n2130_0_0j2 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t2
private theorem n2130_0_0j3 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t3
private theorem n2130_0_0j5 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t5
private theorem n2130_0_0j6 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2130_0_0v (fun _ => activeSpan123) n2130_0_0t6
private theorem n2130_0_0j7 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t7
private theorem n2130_0_0j8 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t8
private theorem n2130_0_0j9 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2130_0_0v (by simp) n2130_0_0t9
private theorem n2130_0_0j4 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2130_valid endpointValue2131_valid endpointPass2130_4
private theorem n2130_0_0j10 : SpanFeatureComponent (atomOwner ⟨2130,by decide⟩) 123 (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2130_valid endpointValue2131_valid endpointPass2130_10
theorem atomReplay2130 : Numerics.SpanFeatureBounds (atomOwner ⟨2130,by decide⟩) (atomSpan ⟨2130,by decide⟩) (atomLeft ⟨2130,by decide⟩) (atomRight ⟨2130,by decide⟩) := by
  have hs : atomSpan ⟨2130,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2130,by decide⟩ = (⟨3492011321,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2130,by decide⟩ = (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2130_0_0j0
  · exact n2130_0_0j1
  · exact n2130_0_0j2
  · exact n2130_0_0j3
  · exact n2130_0_0j4
  · exact n2130_0_0j5
  · exact n2130_0_0j6
  · exact n2130_0_0j7
  · exact n2130_0_0j8
  · exact n2130_0_0j9
  · exact n2130_0_0j10
private theorem n2131_0_0j0 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t0
private theorem n2131_0_0j1 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t1
private theorem n2131_0_0j2 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t2
private theorem n2131_0_0j3 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t3
private theorem n2131_0_0j5 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t5
private theorem n2131_0_0j6 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2131_0_0v (fun _ => activeSpan123) n2131_0_0t6
private theorem n2131_0_0j7 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t7
private theorem n2131_0_0j8 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t8
private theorem n2131_0_0j9 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2131_0_0v (by simp) n2131_0_0t9
private theorem n2131_0_0j4 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2131_valid endpointValue2132_valid endpointPass2131_4
private theorem n2131_0_0j10 : SpanFeatureComponent (atomOwner ⟨2131,by decide⟩) 123 (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) (⟨6820541,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2131_valid endpointValue2132_valid endpointPass2131_10
theorem atomReplay2131 : Numerics.SpanFeatureBounds (atomOwner ⟨2131,by decide⟩) (atomSpan ⟨2131,by decide⟩) (atomLeft ⟨2131,by decide⟩) (atomRight ⟨2131,by decide⟩) := by
  have hs : atomSpan ⟨2131,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2131,by decide⟩ = (⟨1034685667,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2131,by decide⟩ = (⟨6820541,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2131_0_0j0
  · exact n2131_0_0j1
  · exact n2131_0_0j2
  · exact n2131_0_0j3
  · exact n2131_0_0j4
  · exact n2131_0_0j5
  · exact n2131_0_0j6
  · exact n2131_0_0j7
  · exact n2131_0_0j8
  · exact n2131_0_0j9
  · exact n2131_0_0j10
private theorem n2132_0_0j0 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t0
private theorem n2132_0_0j1 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t1
private theorem n2132_0_0j2 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t2
private theorem n2132_0_0j3 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t3
private theorem n2132_0_0j5 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t5
private theorem n2132_0_0j6 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2132_0_0v (fun _ => activeSpan123) n2132_0_0t6
private theorem n2132_0_0j7 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t7
private theorem n2132_0_0j8 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t8
private theorem n2132_0_0j9 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2132_0_0v (by simp) n2132_0_0t9
private theorem n2132_0_0j4 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2132_valid endpointValue2133_valid endpointPass2132_4
private theorem n2132_0_0j10 : SpanFeatureComponent (atomOwner ⟨2132,by decide⟩) 123 (⟨6820541,11059200,by decide,by decide⟩ : ℚ) (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2132_valid endpointValue2133_valid endpointPass2132_10
theorem atomReplay2132 : Numerics.SpanFeatureBounds (atomOwner ⟨2132,by decide⟩) (atomSpan ⟨2132,by decide⟩) (atomLeft ⟨2132,by decide⟩) (atomRight ⟨2132,by decide⟩) := by
  have hs : atomSpan ⟨2132,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2132,by decide⟩ = (⟨6820541,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2132,by decide⟩ = (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2132_0_0j0
  · exact n2132_0_0j1
  · exact n2132_0_0j2
  · exact n2132_0_0j3
  · exact n2132_0_0j4
  · exact n2132_0_0j5
  · exact n2132_0_0j6
  · exact n2132_0_0j7
  · exact n2132_0_0j8
  · exact n2132_0_0j9
  · exact n2132_0_0j10
private theorem n2133_0_0j0 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t0
private theorem n2133_0_0j1 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t1
private theorem n2133_0_0j2 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t2
private theorem n2133_0_0j3 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t3
private theorem n2133_0_0j5 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t5
private theorem n2133_0_0j6 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2133_0_0v (fun _ => activeSpan123) n2133_0_0t6
private theorem n2133_0_0j7 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t7
private theorem n2133_0_0j8 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t8
private theorem n2133_0_0j9 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2133_0_0v (by simp) n2133_0_0t9
private theorem n2133_0_0j4 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2133_valid endpointValue2134_valid endpointPass2133_4
private theorem n2133_0_0j10 : SpanFeatureComponent (atomOwner ⟨2133,by decide⟩) 123 (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) (⟨129341589,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2133_valid endpointValue2134_valid endpointPass2133_10
theorem atomReplay2133 : Numerics.SpanFeatureBounds (atomOwner ⟨2133,by decide⟩) (atomSpan ⟨2133,by decide⟩) (atomLeft ⟨2133,by decide⟩) (atomRight ⟨2133,by decide⟩) := by
  have hs : atomSpan ⟨2133,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2133,by decide⟩ = (⟨27937359343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2133,by decide⟩ = (⟨129341589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2133_0_0j0
  · exact n2133_0_0j1
  · exact n2133_0_0j2
  · exact n2133_0_0j3
  · exact n2133_0_0j4
  · exact n2133_0_0j5
  · exact n2133_0_0j6
  · exact n2133_0_0j7
  · exact n2133_0_0j8
  · exact n2133_0_0j9
  · exact n2133_0_0j10
private theorem n2134_0_0j0 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t0
private theorem n2134_0_0j1 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t1
private theorem n2134_0_0j2 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t2
private theorem n2134_0_0j3 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t3
private theorem n2134_0_0j5 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t5
private theorem n2134_0_0j6 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2134_0_0v (fun _ => activeSpan123) n2134_0_0t6
private theorem n2134_0_0j7 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t7
private theorem n2134_0_0j8 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t8
private theorem n2134_0_0j9 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2134_0_0v (by simp) n2134_0_0t9
private theorem n2134_0_0j4 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2134_valid endpointValue2135_valid endpointPass2134_4
private theorem n2134_0_0j10 : SpanFeatureComponent (atomOwner ⟨2134,by decide⟩) 123 (⟨129341589,209715200,by decide,by decide⟩ : ℚ) (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2134_valid endpointValue2135_valid endpointPass2134_10
theorem atomReplay2134 : Numerics.SpanFeatureBounds (atomOwner ⟨2134,by decide⟩) (atomSpan ⟨2134,by decide⟩) (atomLeft ⟨2134,by decide⟩) (atomRight ⟨2134,by decide⟩) := by
  have hs : atomSpan ⟨2134,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2134,by decide⟩ = (⟨129341589,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2134,by decide⟩ = (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2134_0_0j0
  · exact n2134_0_0j1
  · exact n2134_0_0j2
  · exact n2134_0_0j3
  · exact n2134_0_0j4
  · exact n2134_0_0j5
  · exact n2134_0_0j6
  · exact n2134_0_0j7
  · exact n2134_0_0j8
  · exact n2134_0_0j9
  · exact n2134_0_0j10
private theorem n2135_0_0j0 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t0
private theorem n2135_0_0j1 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t1
private theorem n2135_0_0j2 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t2
private theorem n2135_0_0j3 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t3
private theorem n2135_0_0j5 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t5
private theorem n2135_0_0j6 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2135_0_0v (fun _ => activeSpan123) n2135_0_0t6
private theorem n2135_0_0j7 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t7
private theorem n2135_0_0j8 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t8
private theorem n2135_0_0j9 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2135_0_0v (by simp) n2135_0_0t9
private theorem n2135_0_0j4 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2135_valid endpointValue2136_valid endpointPass2135_4
private theorem n2135_0_0j10 : SpanFeatureComponent (atomOwner ⟨2135,by decide⟩) 123 (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) (⟨436541131,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2135_valid endpointValue2136_valid endpointPass2135_10
theorem atomReplay2135 : Numerics.SpanFeatureBounds (atomOwner ⟨2135,by decide⟩) (atomSpan ⟨2135,by decide⟩) (atomLeft ⟨2135,by decide⟩) (atomRight ⟨2135,by decide⟩) := by
  have hs : atomSpan ⟨2135,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2135,by decide⟩ = (⟨27938207573,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2135,by decide⟩ = (⟨436541131,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2135_0_0j0
  · exact n2135_0_0j1
  · exact n2135_0_0j2
  · exact n2135_0_0j3
  · exact n2135_0_0j4
  · exact n2135_0_0j5
  · exact n2135_0_0j6
  · exact n2135_0_0j7
  · exact n2135_0_0j8
  · exact n2135_0_0j9
  · exact n2135_0_0j10
private theorem n2136_0_0j0 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t0
private theorem n2136_0_0j1 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t1
private theorem n2136_0_0j2 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t2
private theorem n2136_0_0j3 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t3
private theorem n2136_0_0j5 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t5
private theorem n2136_0_0j6 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2136_0_0v (fun _ => activeSpan123) n2136_0_0t6
private theorem n2136_0_0j7 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t7
private theorem n2136_0_0j8 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t8
private theorem n2136_0_0j9 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2136_0_0v (by simp) n2136_0_0t9
private theorem n2136_0_0j4 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2136_valid endpointValue2137_valid endpointPass2136_4
private theorem n2136_0_0j10 : SpanFeatureComponent (atomOwner ⟨2136,by decide⟩) 123 (⟨436541131,707788800,by decide,by decide⟩ : ℚ) (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2136_valid endpointValue2137_valid endpointPass2136_10
theorem atomReplay2136 : Numerics.SpanFeatureBounds (atomOwner ⟨2136,by decide⟩) (atomSpan ⟨2136,by decide⟩) (atomLeft ⟨2136,by decide⟩) (atomRight ⟨2136,by decide⟩) := by
  have hs : atomSpan ⟨2136,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2136,by decide⟩ = (⟨436541131,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2136,by decide⟩ = (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2136_0_0j0
  · exact n2136_0_0j1
  · exact n2136_0_0j2
  · exact n2136_0_0j3
  · exact n2136_0_0j4
  · exact n2136_0_0j5
  · exact n2136_0_0j6
  · exact n2136_0_0j7
  · exact n2136_0_0j8
  · exact n2136_0_0j9
  · exact n2136_0_0j10
private theorem n2137_0_0j0 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t0
private theorem n2137_0_0j1 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t1
private theorem n2137_0_0j2 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t2
private theorem n2137_0_0j3 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t3
private theorem n2137_0_0j5 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t5
private theorem n2137_0_0j6 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2137_0_0v (fun _ => activeSpan123) n2137_0_0t6
private theorem n2137_0_0j7 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t7
private theorem n2137_0_0j8 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t8
private theorem n2137_0_0j9 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2137_0_0v (by simp) n2137_0_0t9
private theorem n2137_0_0j4 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2137_valid endpointValue2138_valid endpointPass2137_4
private theorem n2137_0_0j10 : SpanFeatureComponent (atomOwner ⟨2137,by decide⟩) 123 (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2137_valid endpointValue2138_valid endpointPass2137_10
theorem atomReplay2137 : Numerics.SpanFeatureBounds (atomOwner ⟨2137,by decide⟩) (atomSpan ⟨2137,by decide⟩) (atomLeft ⟨2137,by decide⟩) (atomRight ⟨2137,by decide⟩) := by
  have hs : atomSpan ⟨2137,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2137,by decide⟩ = (⟨1034779913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2137,by decide⟩ = (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2137_0_0j0
  · exact n2137_0_0j1
  · exact n2137_0_0j2
  · exact n2137_0_0j3
  · exact n2137_0_0j4
  · exact n2137_0_0j5
  · exact n2137_0_0j6
  · exact n2137_0_0j7
  · exact n2137_0_0j8
  · exact n2137_0_0j9
  · exact n2137_0_0j10
private theorem n2138_0_0j0 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t0
private theorem n2138_0_0j1 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t1
private theorem n2138_0_0j2 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t2
private theorem n2138_0_0j3 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t3
private theorem n2138_0_0j5 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t5
private theorem n2138_0_0j6 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2138_0_0v (fun _ => activeSpan123) n2138_0_0t6
private theorem n2138_0_0j7 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t7
private theorem n2138_0_0j8 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t8
private theorem n2138_0_0j9 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2138_0_0v (by simp) n2138_0_0t9
private theorem n2138_0_0j4 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2138_valid endpointValue2139_valid endpointPass2138_4
private theorem n2138_0_0j10 : SpanFeatureComponent (atomOwner ⟨2138,by decide⟩) 123 (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2138_valid endpointValue2139_valid endpointPass2138_10
theorem atomReplay2138 : Numerics.SpanFeatureBounds (atomOwner ⟨2138,by decide⟩) (atomSpan ⟨2138,by decide⟩) (atomLeft ⟨2138,by decide⟩) (atomRight ⟨2138,by decide⟩) := by
  have hs : atomSpan ⟨2138,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2138,by decide⟩ = (⟨3492435421,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2138,by decide⟩ = (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2138_0_0j0
  · exact n2138_0_0j1
  · exact n2138_0_0j2
  · exact n2138_0_0j3
  · exact n2138_0_0j4
  · exact n2138_0_0j5
  · exact n2138_0_0j6
  · exact n2138_0_0j7
  · exact n2138_0_0j8
  · exact n2138_0_0j9
  · exact n2138_0_0j10
private theorem n2139_0_0j0 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t0
private theorem n2139_0_0j1 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t1
private theorem n2139_0_0j2 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t2
private theorem n2139_0_0j3 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t3
private theorem n2139_0_0j5 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t5
private theorem n2139_0_0j6 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2139_0_0v (fun _ => activeSpan123) n2139_0_0t6
private theorem n2139_0_0j7 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t7
private theorem n2139_0_0j8 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t8
private theorem n2139_0_0j9 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2139_0_0v (by simp) n2139_0_0t9
private theorem n2139_0_0j4 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2139_valid endpointValue2140_valid endpointPass2139_4
private theorem n2139_0_0j10 : SpanFeatureComponent (atomOwner ⟨2139,by decide⟩) 123 (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) (⟨2021147,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2139_valid endpointValue2140_valid endpointPass2139_10
theorem atomReplay2139 : Numerics.SpanFeatureBounds (atomOwner ⟨2139,by decide⟩) (atomSpan ⟨2139,by decide⟩) (atomLeft ⟨2139,by decide⟩) (atomRight ⟨2139,by decide⟩) := by
  have hs : atomSpan ⟨2139,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2139,by decide⟩ = (⟨27939909529,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2139,by decide⟩ = (⟨2021147,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2139_0_0j0
  · exact n2139_0_0j1
  · exact n2139_0_0j2
  · exact n2139_0_0j3
  · exact n2139_0_0j4
  · exact n2139_0_0j5
  · exact n2139_0_0j6
  · exact n2139_0_0j7
  · exact n2139_0_0j8
  · exact n2139_0_0j9
  · exact n2139_0_0j10
private theorem n2140_0_0j0 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t0
private theorem n2140_0_0j1 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t1
private theorem n2140_0_0j2 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t2
private theorem n2140_0_0j3 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t3
private theorem n2140_0_0j5 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t5
private theorem n2140_0_0j6 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2140_0_0v (fun _ => activeSpan123) n2140_0_0t6
private theorem n2140_0_0j7 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t7
private theorem n2140_0_0j8 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t8
private theorem n2140_0_0j9 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2140_0_0v (by simp) n2140_0_0t9
private theorem n2140_0_0j4 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2140_valid endpointValue2141_valid endpointPass2140_4
private theorem n2140_0_0j10 : SpanFeatureComponent (atomOwner ⟨2140,by decide⟩) 123 (⟨2021147,3276800,by decide,by decide⟩ : ℚ) (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2140_valid endpointValue2141_valid endpointPass2140_10
theorem atomReplay2140 : Numerics.SpanFeatureBounds (atomOwner ⟨2140,by decide⟩) (atomSpan ⟨2140,by decide⟩) (atomLeft ⟨2140,by decide⟩) (atomRight ⟨2140,by decide⟩) := by
  have hs : atomSpan ⟨2140,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2140,by decide⟩ = (⟨2021147,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2140,by decide⟩ = (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2140_0_0j0
  · exact n2140_0_0j1
  · exact n2140_0_0j2
  · exact n2140_0_0j3
  · exact n2140_0_0j4
  · exact n2140_0_0j5
  · exact n2140_0_0j6
  · exact n2140_0_0j7
  · exact n2140_0_0j8
  · exact n2140_0_0j9
  · exact n2140_0_0j10
private theorem n2141_0_0j0 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t0
private theorem n2141_0_0j1 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t1
private theorem n2141_0_0j2 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t2
private theorem n2141_0_0j3 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t3
private theorem n2141_0_0j5 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t5
private theorem n2141_0_0j6 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2141_0_0v (fun _ => activeSpan123) n2141_0_0t6
private theorem n2141_0_0j7 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t7
private theorem n2141_0_0j8 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t8
private theorem n2141_0_0j9 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2141_0_0v (by simp) n2141_0_0t9
private theorem n2141_0_0j4 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2141_valid endpointValue2142_valid endpointPass2141_4
private theorem n2141_0_0j10 : SpanFeatureComponent (atomOwner ⟨2141,by decide⟩) 123 (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2141_valid endpointValue2142_valid endpointPass2141_10
theorem atomReplay2141 : Numerics.SpanFeatureBounds (atomOwner ⟨2141,by decide⟩) (atomSpan ⟨2141,by decide⟩) (atomLeft ⟨2141,by decide⟩) (atomRight ⟨2141,by decide⟩) := by
  have hs : atomSpan ⟨2141,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2141,by decide⟩ = (⟨27940763159,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2141,by decide⟩ = (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2141_0_0j0
  · exact n2141_0_0j1
  · exact n2141_0_0j2
  · exact n2141_0_0j3
  · exact n2141_0_0j4
  · exact n2141_0_0j5
  · exact n2141_0_0j6
  · exact n2141_0_0j7
  · exact n2141_0_0j8
  · exact n2141_0_0j9
  · exact n2141_0_0j10
private theorem n2142_0_0j0 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t0
private theorem n2142_0_0j1 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t1
private theorem n2142_0_0j2 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t2
private theorem n2142_0_0j3 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t3
private theorem n2142_0_0j5 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t5
private theorem n2142_0_0j6 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2142_0_0v (fun _ => activeSpan123) n2142_0_0t6
private theorem n2142_0_0j7 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t7
private theorem n2142_0_0j8 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t8
private theorem n2142_0_0j9 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2142_0_0v (by simp) n2142_0_0t9
private theorem n2142_0_0j4 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2142_valid endpointValue2143_valid endpointPass2142_4
private theorem n2142_0_0j10 : SpanFeatureComponent (atomOwner ⟨2142,by decide⟩) 123 (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2142_valid endpointValue2143_valid endpointPass2142_10
theorem atomReplay2142 : Numerics.SpanFeatureBounds (atomOwner ⟨2142,by decide⟩) (atomSpan ⟨2142,by decide⟩) (atomLeft ⟨2142,by decide⟩) (atomRight ⟨2142,by decide⟩) := by
  have hs : atomSpan ⟨2142,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2142,by decide⟩ = (⟨3492648827,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2142,by decide⟩ = (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2142_0_0j0
  · exact n2142_0_0j1
  · exact n2142_0_0j2
  · exact n2142_0_0j3
  · exact n2142_0_0j4
  · exact n2142_0_0j5
  · exact n2142_0_0j6
  · exact n2142_0_0j7
  · exact n2142_0_0j8
  · exact n2142_0_0j9
  · exact n2142_0_0j10
private theorem n2143_0_0j0 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t0
private theorem n2143_0_0j1 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t1
private theorem n2143_0_0j2 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t2
private theorem n2143_0_0j3 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t3
private theorem n2143_0_0j5 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t5
private theorem n2143_0_0j6 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes123) n2143_0_0v (fun _ => activeSpan123) n2143_0_0t6
private theorem n2143_0_0j7 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t7
private theorem n2143_0_0j8 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t8
private theorem n2143_0_0j9 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n2143_0_0v (by simp) n2143_0_0t9
private theorem n2143_0_0j4 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion130.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue2143_valid endpointValue2144_valid endpointPass2143_4
private theorem n2143_0_0j10 : SpanFeatureComponent (atomOwner ⟨2143,by decide⟩) 123 (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) (⟨436594481,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion378.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue2143_valid endpointValue2144_valid endpointPass2143_10
theorem atomReplay2143 : Numerics.SpanFeatureBounds (atomOwner ⟨2143,by decide⟩) (atomSpan ⟨2143,by decide⟩) (atomLeft ⟨2143,by decide⟩) (atomRight ⟨2143,by decide⟩) := by
  have hs : atomSpan ⟨2143,by decide⟩ = 123 := by decide +kernel
  have hl : atomLeft ⟨2143,by decide⟩ = (⟨1034874759,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨2143,by decide⟩ = (⟨436594481,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n2143_0_0j0
  · exact n2143_0_0j1
  · exact n2143_0_0j2
  · exact n2143_0_0j3
  · exact n2143_0_0j4
  · exact n2143_0_0j5
  · exact n2143_0_0j6
  · exact n2143_0_0j7
  · exact n2143_0_0j8
  · exact n2143_0_0j9
  · exact n2143_0_0j10

theorem replayPart66 : CoversIndices AtomReplayed 2112 2144 := by
  refine coversIndices_of_fin (P := AtomReplayed) 2112 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay2112
  · intro h
    exact atomReplay2113
  · intro h
    exact atomReplay2114
  · intro h
    exact atomReplay2115
  · intro h
    exact atomReplay2116
  · intro h
    exact atomReplay2117
  · intro h
    exact atomReplay2118
  · intro h
    exact atomReplay2119
  · intro h
    exact atomReplay2120
  · intro h
    exact atomReplay2121
  · intro h
    exact atomReplay2122
  · intro h
    exact atomReplay2123
  · intro h
    exact atomReplay2124
  · intro h
    exact atomReplay2125
  · intro h
    exact atomReplay2126
  · intro h
    exact atomReplay2127
  · intro h
    exact atomReplay2128
  · intro h
    exact atomReplay2129
  · intro h
    exact atomReplay2130
  · intro h
    exact atomReplay2131
  · intro h
    exact atomReplay2132
  · intro h
    exact atomReplay2133
  · intro h
    exact atomReplay2134
  · intro h
    exact atomReplay2135
  · intro h
    exact atomReplay2136
  · intro h
    exact atomReplay2137
  · intro h
    exact atomReplay2138
  · intro h
    exact atomReplay2139
  · intro h
    exact atomReplay2140
  · intro h
    exact atomReplay2141
  · intro h
    exact atomReplay2142
  · intro h
    exact atomReplay2143
end Frankl.CertificateFeature
