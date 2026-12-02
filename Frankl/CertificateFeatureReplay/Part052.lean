import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part052
import Frankl.CertificateFeatureReplay.Part050
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1664_0_0j0 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t0
private theorem n1664_0_0j1 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t1
private theorem n1664_0_0j2 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t2
private theorem n1664_0_0j3 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t3
private theorem n1664_0_0j5 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t5
private theorem n1664_0_0j6 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1664_0_0v (fun _ => activeSpan122) n1664_0_0t6
private theorem n1664_0_0j7 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t7
private theorem n1664_0_0j8 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t8
private theorem n1664_0_0j9 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1664_0_0v (by simp) n1664_0_0t9
private theorem n1664_0_0j4 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1664_valid endpointValue1665_valid endpointPass1664_4
private theorem n1664_0_0j10 : SpanFeatureComponent (atomOwner ⟨1664,by decide⟩) 122 (⟨128721017,209715200,by decide,by decide⟩ : ℚ) (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1664_valid endpointValue1665_valid endpointPass1664_10
theorem atomReplay1664 : Numerics.SpanFeatureBounds (atomOwner ⟨1664,by decide⟩) (atomSpan ⟨1664,by decide⟩) (atomLeft ⟨1664,by decide⟩) (atomRight ⟨1664,by decide⟩) := by
  have hs : atomSpan ⟨1664,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1664,by decide⟩ = (⟨128721017,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1664,by decide⟩ = (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1664_0_0j0
  · exact n1664_0_0j1
  · exact n1664_0_0j2
  · exact n1664_0_0j3
  · exact n1664_0_0j4
  · exact n1664_0_0j5
  · exact n1664_0_0j6
  · exact n1664_0_0j7
  · exact n1664_0_0j8
  · exact n1664_0_0j9
  · exact n1664_0_0j10
private theorem n1665_0_0j0 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t0
private theorem n1665_0_0j1 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t1
private theorem n1665_0_0j2 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t2
private theorem n1665_0_0j3 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t3
private theorem n1665_0_0j5 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t5
private theorem n1665_0_0j6 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1665_0_0v (fun _ => activeSpan122) n1665_0_0t6
private theorem n1665_0_0j7 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t7
private theorem n1665_0_0j8 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t8
private theorem n1665_0_0j9 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1665_0_0v (by simp) n1665_0_0t9
private theorem n1665_0_0j4 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1665_valid endpointValue1666_valid endpointPass1665_4
private theorem n1665_0_0j10 : SpanFeatureComponent (atomOwner ⟨1665,by decide⟩) 122 (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) (⟨86889089,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1665_valid endpointValue1666_valid endpointPass1665_10
theorem atomReplay1665 : Numerics.SpanFeatureBounds (atomOwner ⟨1665,by decide⟩) (atomSpan ⟨1665,by decide⟩) (atomLeft ⟨1665,by decide⟩) (atomRight ⟨1665,by decide⟩) := by
  have hs : atomSpan ⟨1665,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1665,by decide⟩ = (⟨27804124493,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1665,by decide⟩ = (⟨86889089,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1665_0_0j0
  · exact n1665_0_0j1
  · exact n1665_0_0j2
  · exact n1665_0_0j3
  · exact n1665_0_0j4
  · exact n1665_0_0j5
  · exact n1665_0_0j6
  · exact n1665_0_0j7
  · exact n1665_0_0j8
  · exact n1665_0_0j9
  · exact n1665_0_0j10
private theorem n1666_0_0j0 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t0
private theorem n1666_0_0j1 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t1
private theorem n1666_0_0j2 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t2
private theorem n1666_0_0j3 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t3
private theorem n1666_0_0j5 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t5
private theorem n1666_0_0j6 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1666_0_0v (fun _ => activeSpan122) n1666_0_0t6
private theorem n1666_0_0j7 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t7
private theorem n1666_0_0j8 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t8
private theorem n1666_0_0j9 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1666_0_0v (by simp) n1666_0_0t9
private theorem n1666_0_0j4 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1666_valid endpointValue1667_valid endpointPass1666_4
private theorem n1666_0_0j10 : SpanFeatureComponent (atomOwner ⟨1666,by decide⟩) 122 (⟨86889089,141557760,by decide,by decide⟩ : ℚ) (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1666_valid endpointValue1667_valid endpointPass1666_10
theorem atomReplay1666 : Numerics.SpanFeatureBounds (atomOwner ⟨1666,by decide⟩) (atomSpan ⟨1666,by decide⟩) (atomLeft ⟨1666,by decide⟩) (atomRight ⟨1666,by decide⟩) := by
  have hs : atomSpan ⟨1666,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1666,by decide⟩ = (⟨86889089,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1666,by decide⟩ = (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1666_0_0j0
  · exact n1666_0_0j1
  · exact n1666_0_0j2
  · exact n1666_0_0j3
  · exact n1666_0_0j4
  · exact n1666_0_0j5
  · exact n1666_0_0j6
  · exact n1666_0_0j7
  · exact n1666_0_0j8
  · exact n1666_0_0j9
  · exact n1666_0_0j10
private theorem n1667_0_0j0 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t0
private theorem n1667_0_0j1 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t1
private theorem n1667_0_0j2 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t2
private theorem n1667_0_0j3 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t3
private theorem n1667_0_0j5 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t5
private theorem n1667_0_0j6 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1667_0_0v (fun _ => activeSpan122) n1667_0_0t6
private theorem n1667_0_0j7 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t7
private theorem n1667_0_0j8 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t8
private theorem n1667_0_0j9 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1667_0_0v (by simp) n1667_0_0t9
private theorem n1667_0_0j4 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1667_valid endpointValue1668_valid endpointPass1667_4
private theorem n1667_0_0j10 : SpanFeatureComponent (atomOwner ⟨1667,by decide⟩) 122 (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1667_valid endpointValue1668_valid endpointPass1667_10
theorem atomReplay1667 : Numerics.SpanFeatureBounds (atomOwner ⟨1667,by decide⟩) (atomSpan ⟨1667,by decide⟩) (atomLeft ⟨1667,by decide⟩) (atomRight ⟨1667,by decide⟩) := by
  have hs : atomSpan ⟨1667,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1667,by decide⟩ = (⟨1029810801,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1667,by decide⟩ = (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1667_0_0j0
  · exact n1667_0_0j1
  · exact n1667_0_0j2
  · exact n1667_0_0j3
  · exact n1667_0_0j4
  · exact n1667_0_0j5
  · exact n1667_0_0j6
  · exact n1667_0_0j7
  · exact n1667_0_0j8
  · exact n1667_0_0j9
  · exact n1667_0_0j10
private theorem n1668_0_0j0 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t0
private theorem n1668_0_0j1 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t1
private theorem n1668_0_0j2 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t2
private theorem n1668_0_0j3 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t3
private theorem n1668_0_0j5 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t5
private theorem n1668_0_0j6 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1668_0_0v (fun _ => activeSpan122) n1668_0_0t6
private theorem n1668_0_0j7 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t7
private theorem n1668_0_0j8 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t8
private theorem n1668_0_0j9 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1668_0_0v (by simp) n1668_0_0t9
private theorem n1668_0_0j4 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1668_valid endpointValue1669_valid endpointPass1668_4
private theorem n1668_0_0j10 : SpanFeatureComponent (atomOwner ⟨1668,by decide⟩) 122 (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1668_valid endpointValue1669_valid endpointPass1668_10
theorem atomReplay1668 : Numerics.SpanFeatureBounds (atomOwner ⟨1668,by decide⟩) (atomSpan ⟨1668,by decide⟩) (atomLeft ⟨1668,by decide⟩) (atomRight ⟨1668,by decide⟩) := by
  have hs : atomSpan ⟨1668,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1668,by decide⟩ = (⟨3475659241,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1668,by decide⟩ = (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1668_0_0j0
  · exact n1668_0_0j1
  · exact n1668_0_0j2
  · exact n1668_0_0j3
  · exact n1668_0_0j4
  · exact n1668_0_0j5
  · exact n1668_0_0j6
  · exact n1668_0_0j7
  · exact n1668_0_0j8
  · exact n1668_0_0j9
  · exact n1668_0_0j10
private theorem n1669_0_0j0 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t0
private theorem n1669_0_0j1 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t1
private theorem n1669_0_0j2 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t2
private theorem n1669_0_0j3 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t3
private theorem n1669_0_0j5 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t5
private theorem n1669_0_0j6 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1669_0_0v (fun _ => activeSpan122) n1669_0_0t6
private theorem n1669_0_0j7 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t7
private theorem n1669_0_0j8 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t8
private theorem n1669_0_0j9 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1669_0_0v (by simp) n1669_0_0t9
private theorem n1669_0_0j4 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1669_valid endpointValue1670_valid endpointPass1669_4
private theorem n1669_0_0j10 : SpanFeatureComponent (atomOwner ⟨1669,by decide⟩) 122 (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) (⟨251429,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1669_valid endpointValue1670_valid endpointPass1669_10
theorem atomReplay1669 : Numerics.SpanFeatureBounds (atomOwner ⟨1669,by decide⟩) (atomSpan ⟨1669,by decide⟩) (atomLeft ⟨1669,by decide⟩) (atomRight ⟨1669,by decide⟩) := by
  have hs : atomSpan ⟨1669,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1669,by decide⟩ = (⟨27805655377,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1669,by decide⟩ = (⟨251429,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1669_0_0j0
  · exact n1669_0_0j1
  · exact n1669_0_0j2
  · exact n1669_0_0j3
  · exact n1669_0_0j4
  · exact n1669_0_0j5
  · exact n1669_0_0j6
  · exact n1669_0_0j7
  · exact n1669_0_0j8
  · exact n1669_0_0j9
  · exact n1669_0_0j10
private theorem n1670_0_0j0 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t0
private theorem n1670_0_0j1 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t1
private theorem n1670_0_0j2 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t2
private theorem n1670_0_0j3 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t3
private theorem n1670_0_0j5 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t5
private theorem n1670_0_0j6 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1670_0_0v (fun _ => activeSpan122) n1670_0_0t6
private theorem n1670_0_0j7 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t7
private theorem n1670_0_0j8 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t8
private theorem n1670_0_0j9 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1670_0_0v (by simp) n1670_0_0t9
private theorem n1670_0_0j4 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1670_valid endpointValue1671_valid endpointPass1670_4
private theorem n1670_0_0j10 : SpanFeatureComponent (atomOwner ⟨1670,by decide⟩) 122 (⟨251429,409600,by decide,by decide⟩ : ℚ) (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1670_valid endpointValue1671_valid endpointPass1670_10
theorem atomReplay1670 : Numerics.SpanFeatureBounds (atomOwner ⟨1670,by decide⟩) (atomSpan ⟨1670,by decide⟩) (atomLeft ⟨1670,by decide⟩) (atomRight ⟨1670,by decide⟩) := by
  have hs : atomSpan ⟨1670,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1670,by decide⟩ = (⟨251429,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1670,by decide⟩ = (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1670_0_0j0
  · exact n1670_0_0j1
  · exact n1670_0_0j2
  · exact n1670_0_0j3
  · exact n1670_0_0j4
  · exact n1670_0_0j5
  · exact n1670_0_0j6
  · exact n1670_0_0j7
  · exact n1670_0_0j8
  · exact n1670_0_0j9
  · exact n1670_0_0j10
private theorem n1671_0_0j0 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t0
private theorem n1671_0_0j1 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t1
private theorem n1671_0_0j2 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t2
private theorem n1671_0_0j3 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t3
private theorem n1671_0_0j5 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t5
private theorem n1671_0_0j6 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1671_0_0v (fun _ => activeSpan122) n1671_0_0t6
private theorem n1671_0_0j7 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t7
private theorem n1671_0_0j8 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t8
private theorem n1671_0_0j9 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1671_0_0v (by simp) n1671_0_0t9
private theorem n1671_0_0j4 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1671_valid endpointValue1672_valid endpointPass1671_4
private theorem n1671_0_0j10 : SpanFeatureComponent (atomOwner ⟨1671,by decide⟩) 122 (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1671_valid endpointValue1672_valid endpointPass1671_10
theorem atomReplay1671 : Numerics.SpanFeatureBounds (atomOwner ⟨1671,by decide⟩) (atomSpan ⟨1671,by decide⟩) (atomLeft ⟨1671,by decide⟩) (atomRight ⟨1671,by decide⟩) := by
  have hs : atomSpan ⟨1671,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1671,by decide⟩ = (⟨5561283139,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1671,by decide⟩ = (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1671_0_0j0
  · exact n1671_0_0j1
  · exact n1671_0_0j2
  · exact n1671_0_0j3
  · exact n1671_0_0j4
  · exact n1671_0_0j5
  · exact n1671_0_0j6
  · exact n1671_0_0j7
  · exact n1671_0_0j8
  · exact n1671_0_0j9
  · exact n1671_0_0j10
private theorem n1672_0_0j0 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t0
private theorem n1672_0_0j1 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t1
private theorem n1672_0_0j2 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t2
private theorem n1672_0_0j3 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t3
private theorem n1672_0_0j5 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t5
private theorem n1672_0_0j6 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1672_0_0v (fun _ => activeSpan122) n1672_0_0t6
private theorem n1672_0_0j7 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t7
private theorem n1672_0_0j8 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t8
private theorem n1672_0_0j9 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1672_0_0v (by simp) n1672_0_0t9
private theorem n1672_0_0j4 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1672_valid endpointValue1673_valid endpointPass1672_4
private theorem n1672_0_0j10 : SpanFeatureComponent (atomOwner ⟨1672,by decide⟩) 122 (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1672_valid endpointValue1673_valid endpointPass1672_10
theorem atomReplay1672 : Numerics.SpanFeatureBounds (atomOwner ⟨1672,by decide⟩) (atomSpan ⟨1672,by decide⟩) (atomLeft ⟨1672,by decide⟩) (atomRight ⟨1672,by decide⟩) := by
  have hs : atomSpan ⟨1672,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1672,by decide⟩ = (⟨3475849319,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1672,by decide⟩ = (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1672_0_0j0
  · exact n1672_0_0j1
  · exact n1672_0_0j2
  · exact n1672_0_0j3
  · exact n1672_0_0j4
  · exact n1672_0_0j5
  · exact n1672_0_0j6
  · exact n1672_0_0j7
  · exact n1672_0_0j8
  · exact n1672_0_0j9
  · exact n1672_0_0j10
private theorem n1673_0_0j0 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t0
private theorem n1673_0_0j1 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t1
private theorem n1673_0_0j2 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t2
private theorem n1673_0_0j3 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t3
private theorem n1673_0_0j5 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t5
private theorem n1673_0_0j6 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1673_0_0v (fun _ => activeSpan122) n1673_0_0t6
private theorem n1673_0_0j7 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t7
private theorem n1673_0_0j8 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t8
private theorem n1673_0_0j9 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1673_0_0v (by simp) n1673_0_0t9
private theorem n1673_0_0j4 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1673_valid endpointValue1674_valid endpointPass1673_4
private theorem n1673_0_0j10 : SpanFeatureComponent (atomOwner ⟨1673,by decide⟩) 122 (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) (⟨434492963,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1673_valid endpointValue1674_valid endpointPass1673_10
theorem atomReplay1673 : Numerics.SpanFeatureBounds (atomOwner ⟨1673,by decide⟩) (atomSpan ⟨1673,by decide⟩) (atomLeft ⟨1673,by decide⟩) (atomRight ⟨1673,by decide⟩) := by
  have hs : atomSpan ⟨1673,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1673,by decide⟩ = (⟨1029895279,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1673,by decide⟩ = (⟨434492963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1673_0_0j0
  · exact n1673_0_0j1
  · exact n1673_0_0j2
  · exact n1673_0_0j3
  · exact n1673_0_0j4
  · exact n1673_0_0j5
  · exact n1673_0_0j6
  · exact n1673_0_0j7
  · exact n1673_0_0j8
  · exact n1673_0_0j9
  · exact n1673_0_0j10
private theorem n1674_0_0j0 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t0
private theorem n1674_0_0j1 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t1
private theorem n1674_0_0j2 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t2
private theorem n1674_0_0j3 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t3
private theorem n1674_0_0j5 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t5
private theorem n1674_0_0j6 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1674_0_0v (fun _ => activeSpan122) n1674_0_0t6
private theorem n1674_0_0j7 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t7
private theorem n1674_0_0j8 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t8
private theorem n1674_0_0j9 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1674_0_0v (by simp) n1674_0_0t9
private theorem n1674_0_0j4 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1674_valid endpointValue1675_valid endpointPass1674_4
private theorem n1674_0_0j10 : SpanFeatureComponent (atomOwner ⟨1674,by decide⟩) 122 (⟨434492963,707788800,by decide,by decide⟩ : ℚ) (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1674_valid endpointValue1675_valid endpointPass1674_10
theorem atomReplay1674 : Numerics.SpanFeatureBounds (atomOwner ⟨1674,by decide⟩) (atomSpan ⟨1674,by decide⟩) (atomLeft ⟨1674,by decide⟩) (atomRight ⟨1674,by decide⟩) := by
  have hs : atomSpan ⟨1674,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1674,by decide⟩ = (⟨434492963,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1674,by decide⟩ = (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1674_0_0j0
  · exact n1674_0_0j1
  · exact n1674_0_0j2
  · exact n1674_0_0j3
  · exact n1674_0_0j4
  · exact n1674_0_0j5
  · exact n1674_0_0j6
  · exact n1674_0_0j7
  · exact n1674_0_0j8
  · exact n1674_0_0j9
  · exact n1674_0_0j10
private theorem n1675_0_0j0 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t0
private theorem n1675_0_0j1 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t1
private theorem n1675_0_0j2 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t2
private theorem n1675_0_0j3 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t3
private theorem n1675_0_0j5 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t5
private theorem n1675_0_0j6 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1675_0_0v (fun _ => activeSpan122) n1675_0_0t6
private theorem n1675_0_0j7 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t7
private theorem n1675_0_0j8 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t8
private theorem n1675_0_0j9 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1675_0_0v (by simp) n1675_0_0t9
private theorem n1675_0_0j4 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1675_valid endpointValue1676_valid endpointPass1675_4
private theorem n1675_0_0j10 : SpanFeatureComponent (atomOwner ⟨1675,by decide⟩) 122 (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) (⟨25748427,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1675_valid endpointValue1676_valid endpointPass1675_10
theorem atomReplay1675 : Numerics.SpanFeatureBounds (atomOwner ⟨1675,by decide⟩) (atomSpan ⟨1675,by decide⟩) (atomLeft ⟨1675,by decide⟩) (atomRight ⟨1675,by decide⟩) := by
  have hs : atomSpan ⟨1675,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1675,by decide⟩ = (⟨27807925843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1675,by decide⟩ = (⟨25748427,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1675_0_0j0
  · exact n1675_0_0j1
  · exact n1675_0_0j2
  · exact n1675_0_0j3
  · exact n1675_0_0j4
  · exact n1675_0_0j5
  · exact n1675_0_0j6
  · exact n1675_0_0j7
  · exact n1675_0_0j8
  · exact n1675_0_0j9
  · exact n1675_0_0j10
private theorem n1676_0_0j0 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t0
private theorem n1676_0_0j1 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t1
private theorem n1676_0_0j2 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t2
private theorem n1676_0_0j3 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t3
private theorem n1676_0_0j5 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t5
private theorem n1676_0_0j6 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1676_0_0v (fun _ => activeSpan122) n1676_0_0t6
private theorem n1676_0_0j7 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t7
private theorem n1676_0_0j8 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t8
private theorem n1676_0_0j9 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1676_0_0v (by simp) n1676_0_0t9
private theorem n1676_0_0j4 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1676_valid endpointValue1677_valid endpointPass1676_4
private theorem n1676_0_0j10 : SpanFeatureComponent (atomOwner ⟨1676,by decide⟩) 122 (⟨25748427,41943040,by decide,by decide⟩ : ℚ) (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1676_valid endpointValue1677_valid endpointPass1676_10
theorem atomReplay1676 : Numerics.SpanFeatureBounds (atomOwner ⟨1676,by decide⟩) (atomSpan ⟨1676,by decide⟩) (atomLeft ⟨1676,by decide⟩) (atomRight ⟨1676,by decide⟩) := by
  have hs : atomSpan ⟨1676,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1676,by decide⟩ = (⟨25748427,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1676,by decide⟩ = (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1676_0_0j0
  · exact n1676_0_0j1
  · exact n1676_0_0j2
  · exact n1676_0_0j3
  · exact n1676_0_0j4
  · exact n1676_0_0j5
  · exact n1676_0_0j6
  · exact n1676_0_0j7
  · exact n1676_0_0j8
  · exact n1676_0_0j9
  · exact n1676_0_0j10
private theorem n1677_0_0j0 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t0
private theorem n1677_0_0j1 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t1
private theorem n1677_0_0j2 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t2
private theorem n1677_0_0j3 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t3
private theorem n1677_0_0j5 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t5
private theorem n1677_0_0j6 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1677_0_0v (fun _ => activeSpan122) n1677_0_0t6
private theorem n1677_0_0j7 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t7
private theorem n1677_0_0j8 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t8
private theorem n1677_0_0j9 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1677_0_0v (by simp) n1677_0_0t9
private theorem n1677_0_0j4 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1677_valid endpointValue1678_valid endpointPass1677_4
private theorem n1677_0_0j10 : SpanFeatureComponent (atomOwner ⟨1677,by decide⟩) 122 (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) (⟨54314549,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1677_valid endpointValue1678_valid endpointPass1677_10
theorem atomReplay1677 : Numerics.SpanFeatureBounds (atomOwner ⟨1677,by decide⟩) (atomSpan ⟨1677,by decide⟩) (atomLeft ⟨1677,by decide⟩) (atomRight ⟨1677,by decide⟩) := by
  have hs : atomSpan ⟨1677,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1677,by decide⟩ = (⟨27808675577,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1677,by decide⟩ = (⟨54314549,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1677_0_0j0
  · exact n1677_0_0j1
  · exact n1677_0_0j2
  · exact n1677_0_0j3
  · exact n1677_0_0j4
  · exact n1677_0_0j5
  · exact n1677_0_0j6
  · exact n1677_0_0j7
  · exact n1677_0_0j8
  · exact n1677_0_0j9
  · exact n1677_0_0j10
private theorem n1678_0_0j0 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t0
private theorem n1678_0_0j1 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t1
private theorem n1678_0_0j2 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t2
private theorem n1678_0_0j3 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t3
private theorem n1678_0_0j5 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t5
private theorem n1678_0_0j6 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1678_0_0v (fun _ => activeSpan122) n1678_0_0t6
private theorem n1678_0_0j7 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t7
private theorem n1678_0_0j8 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t8
private theorem n1678_0_0j9 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1678_0_0v (by simp) n1678_0_0t9
private theorem n1678_0_0j4 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1678_valid endpointValue1679_valid endpointPass1678_4
private theorem n1678_0_0j10 : SpanFeatureComponent (atomOwner ⟨1678,by decide⟩) 122 (⟨54314549,88473600,by decide,by decide⟩ : ℚ) (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1678_valid endpointValue1679_valid endpointPass1678_10
theorem atomReplay1678 : Numerics.SpanFeatureBounds (atomOwner ⟨1678,by decide⟩) (atomSpan ⟨1678,by decide⟩) (atomLeft ⟨1678,by decide⟩) (atomRight ⟨1678,by decide⟩) := by
  have hs : atomSpan ⟨1678,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1678,by decide⟩ = (⟨54314549,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1678,by decide⟩ = (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1678_0_0j0
  · exact n1678_0_0j1
  · exact n1678_0_0j2
  · exact n1678_0_0j3
  · exact n1678_0_0j4
  · exact n1678_0_0j5
  · exact n1678_0_0j6
  · exact n1678_0_0j7
  · exact n1678_0_0j8
  · exact n1678_0_0j9
  · exact n1678_0_0j10
private theorem n1679_0_0j0 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t0
private theorem n1679_0_0j1 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t1
private theorem n1679_0_0j2 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t2
private theorem n1679_0_0j3 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t3
private theorem n1679_0_0j5 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t5
private theorem n1679_0_0j6 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1679_0_0v (fun _ => activeSpan122) n1679_0_0t6
private theorem n1679_0_0j7 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t7
private theorem n1679_0_0j8 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t8
private theorem n1679_0_0j9 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1679_0_0v (by simp) n1679_0_0t9
private theorem n1679_0_0j4 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1679_valid endpointValue1680_valid endpointPass1679_4
private theorem n1679_0_0j10 : SpanFeatureComponent (atomOwner ⟨1679,by decide⟩) 122 (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1679_valid endpointValue1680_valid endpointPass1679_10
theorem atomReplay1679 : Numerics.SpanFeatureBounds (atomOwner ⟨1679,by decide⟩) (atomSpan ⟨1679,by decide⟩) (atomLeft ⟨1679,by decide⟩) (atomRight ⟨1679,by decide⟩) := by
  have hs : atomSpan ⟨1679,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1679,by decide⟩ = (⟨1029978581,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1679,by decide⟩ = (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1679_0_0j0
  · exact n1679_0_0j1
  · exact n1679_0_0j2
  · exact n1679_0_0j3
  · exact n1679_0_0j4
  · exact n1679_0_0j5
  · exact n1679_0_0j6
  · exact n1679_0_0j7
  · exact n1679_0_0j8
  · exact n1679_0_0j9
  · exact n1679_0_0j10
private theorem n1680_0_0j0 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t0
private theorem n1680_0_0j1 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t1
private theorem n1680_0_0j2 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t2
private theorem n1680_0_0j3 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t3
private theorem n1680_0_0j5 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t5
private theorem n1680_0_0j6 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1680_0_0v (fun _ => activeSpan122) n1680_0_0t6
private theorem n1680_0_0j7 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t7
private theorem n1680_0_0j8 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t8
private theorem n1680_0_0j9 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1680_0_0v (by simp) n1680_0_0t9
private theorem n1680_0_0j4 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1680_valid endpointValue1681_valid endpointPass1680_4
private theorem n1680_0_0j10 : SpanFeatureComponent (atomOwner ⟨1680,by decide⟩) 122 (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1680_valid endpointValue1681_valid endpointPass1680_10
theorem atomReplay1680 : Numerics.SpanFeatureBounds (atomOwner ⟨1680,by decide⟩) (atomSpan ⟨1680,by decide⟩) (atomLeft ⟨1680,by decide⟩) (atomRight ⟨1680,by decide⟩) := by
  have hs : atomSpan ⟨1680,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1680,by decide⟩ = (⟨3476224171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1680,by decide⟩ = (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1680_0_0j0
  · exact n1680_0_0j1
  · exact n1680_0_0j2
  · exact n1680_0_0j3
  · exact n1680_0_0j4
  · exact n1680_0_0j5
  · exact n1680_0_0j6
  · exact n1680_0_0j7
  · exact n1680_0_0j8
  · exact n1680_0_0j9
  · exact n1680_0_0j10
private theorem n1681_0_0j0 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t0
private theorem n1681_0_0j1 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t1
private theorem n1681_0_0j2 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t2
private theorem n1681_0_0j3 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t3
private theorem n1681_0_0j5 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t5
private theorem n1681_0_0j6 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1681_0_0v (fun _ => activeSpan122) n1681_0_0t6
private theorem n1681_0_0j7 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t7
private theorem n1681_0_0j8 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t8
private theorem n1681_0_0j9 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1681_0_0v (by simp) n1681_0_0t9
private theorem n1681_0_0j4 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1681_valid endpointValue1682_valid endpointPass1681_4
private theorem n1681_0_0j10 : SpanFeatureComponent (atomOwner ⟨1681,by decide⟩) 122 (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) (⟨16094059,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1681_valid endpointValue1682_valid endpointPass1681_10
theorem atomReplay1681 : Numerics.SpanFeatureBounds (atomOwner ⟨1681,by decide⟩) (atomSpan ⟨1681,by decide⟩) (atomLeft ⟨1681,by decide⟩) (atomRight ⟨1681,by decide⟩) := by
  have hs : atomSpan ⟨1681,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1681,by decide⟩ = (⟨1112406565,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1681,by decide⟩ = (⟨16094059,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1681_0_0j0
  · exact n1681_0_0j1
  · exact n1681_0_0j2
  · exact n1681_0_0j3
  · exact n1681_0_0j4
  · exact n1681_0_0j5
  · exact n1681_0_0j6
  · exact n1681_0_0j7
  · exact n1681_0_0j8
  · exact n1681_0_0j9
  · exact n1681_0_0j10
private theorem n1682_0_0j0 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t0
private theorem n1682_0_0j1 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t1
private theorem n1682_0_0j2 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t2
private theorem n1682_0_0j3 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t3
private theorem n1682_0_0j5 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t5
private theorem n1682_0_0j6 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1682_0_0v (fun _ => activeSpan122) n1682_0_0t6
private theorem n1682_0_0j7 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t7
private theorem n1682_0_0j8 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t8
private theorem n1682_0_0j9 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1682_0_0v (by simp) n1682_0_0t9
private theorem n1682_0_0j4 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1682_valid endpointValue1683_valid endpointPass1682_4
private theorem n1682_0_0j10 : SpanFeatureComponent (atomOwner ⟨1682,by decide⟩) 122 (⟨16094059,26214400,by decide,by decide⟩ : ℚ) (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1682_valid endpointValue1683_valid endpointPass1682_10
theorem atomReplay1682 : Numerics.SpanFeatureBounds (atomOwner ⟨1682,by decide⟩) (atomSpan ⟨1682,by decide⟩) (atomLeft ⟨1682,by decide⟩) (atomRight ⟨1682,by decide⟩) := by
  have hs : atomSpan ⟨1682,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1682,by decide⟩ = (⟨16094059,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1682,by decide⟩ = (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1682_0_0j0
  · exact n1682_0_0j1
  · exact n1682_0_0j2
  · exact n1682_0_0j3
  · exact n1682_0_0j4
  · exact n1682_0_0j5
  · exact n1682_0_0j6
  · exact n1682_0_0j7
  · exact n1682_0_0j8
  · exact n1682_0_0j9
  · exact n1682_0_0j10
private theorem n1683_0_0j0 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t0
private theorem n1683_0_0j1 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t1
private theorem n1683_0_0j2 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t2
private theorem n1683_0_0j3 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t3
private theorem n1683_0_0j5 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t5
private theorem n1683_0_0j6 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1683_0_0v (fun _ => activeSpan122) n1683_0_0t6
private theorem n1683_0_0j7 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t7
private theorem n1683_0_0j8 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t8
private theorem n1683_0_0j9 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1683_0_0v (by simp) n1683_0_0t9
private theorem n1683_0_0j4 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1683_valid endpointValue1684_valid endpointPass1683_4
private theorem n1683_0_0j10 : SpanFeatureComponent (atomOwner ⟨1683,by decide⟩) 122 (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1683_valid endpointValue1684_valid endpointPass1683_10
theorem atomReplay1683 : Numerics.SpanFeatureBounds (atomOwner ⟨1683,by decide⟩) (atomSpan ⟨1683,by decide⟩) (atomLeft ⟨1683,by decide⟩) (atomRight ⟨1683,by decide⟩) := by
  have hs : atomSpan ⟨1683,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1683,by decide⟩ = (⟨27810902843,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1683,by decide⟩ = (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1683_0_0j0
  · exact n1683_0_0j1
  · exact n1683_0_0j2
  · exact n1683_0_0j3
  · exact n1683_0_0j4
  · exact n1683_0_0j5
  · exact n1683_0_0j6
  · exact n1683_0_0j7
  · exact n1683_0_0j8
  · exact n1683_0_0j9
  · exact n1683_0_0j10
private theorem n1684_0_0j0 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t0
private theorem n1684_0_0j1 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t1
private theorem n1684_0_0j2 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t2
private theorem n1684_0_0j3 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t3
private theorem n1684_0_0j5 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t5
private theorem n1684_0_0j6 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1684_0_0v (fun _ => activeSpan122) n1684_0_0t6
private theorem n1684_0_0j7 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t7
private theorem n1684_0_0j8 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t8
private theorem n1684_0_0j9 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1684_0_0v (by simp) n1684_0_0t9
private theorem n1684_0_0j4 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1684_valid endpointValue1685_valid endpointPass1684_4
private theorem n1684_0_0j10 : SpanFeatureComponent (atomOwner ⟨1684,by decide⟩) 122 (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1684_valid endpointValue1685_valid endpointPass1684_10
theorem atomReplay1684 : Numerics.SpanFeatureBounds (atomOwner ⟨1684,by decide⟩) (atomSpan ⟨1684,by decide⟩) (atomLeft ⟨1684,by decide⟩) (atomRight ⟨1684,by decide⟩) := by
  have hs : atomSpan ⟨1684,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1684,by decide⟩ = (⟨3476408849,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1684,by decide⟩ = (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1684_0_0j0
  · exact n1684_0_0j1
  · exact n1684_0_0j2
  · exact n1684_0_0j3
  · exact n1684_0_0j4
  · exact n1684_0_0j5
  · exact n1684_0_0j6
  · exact n1684_0_0j7
  · exact n1684_0_0j8
  · exact n1684_0_0j9
  · exact n1684_0_0j10
private theorem n1685_0_0j0 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t0
private theorem n1685_0_0j1 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t1
private theorem n1685_0_0j2 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t2
private theorem n1685_0_0j3 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t3
private theorem n1685_0_0j5 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t5
private theorem n1685_0_0j6 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1685_0_0v (fun _ => activeSpan122) n1685_0_0t6
private theorem n1685_0_0j7 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t7
private theorem n1685_0_0j8 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t8
private theorem n1685_0_0j9 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1685_0_0v (by simp) n1685_0_0t9
private theorem n1685_0_0j4 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1685_valid endpointValue1686_valid endpointPass1685_4
private theorem n1685_0_0j10 : SpanFeatureComponent (atomOwner ⟨1685,by decide⟩) 122 (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) (⟨169751,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1685_valid endpointValue1686_valid endpointPass1685_10
theorem atomReplay1685 : Numerics.SpanFeatureBounds (atomOwner ⟨1685,by decide⟩) (atomSpan ⟨1685,by decide⟩) (atomLeft ⟨1685,by decide⟩) (atomRight ⟨1685,by decide⟩) := by
  have hs : atomSpan ⟨1685,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1685,by decide⟩ = (⟨1030060659,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1685,by decide⟩ = (⟨169751,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1685_0_0j0
  · exact n1685_0_0j1
  · exact n1685_0_0j2
  · exact n1685_0_0j3
  · exact n1685_0_0j4
  · exact n1685_0_0j5
  · exact n1685_0_0j6
  · exact n1685_0_0j7
  · exact n1685_0_0j8
  · exact n1685_0_0j9
  · exact n1685_0_0j10
private theorem n1686_0_0j0 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t0
private theorem n1686_0_0j1 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t1
private theorem n1686_0_0j2 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t2
private theorem n1686_0_0j3 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t3
private theorem n1686_0_0j5 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t5
private theorem n1686_0_0j6 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1686_0_0v (fun _ => activeSpan122) n1686_0_0t6
private theorem n1686_0_0j7 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t7
private theorem n1686_0_0j8 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t8
private theorem n1686_0_0j9 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1686_0_0v (by simp) n1686_0_0t9
private theorem n1686_0_0j4 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1686_valid endpointValue1687_valid endpointPass1686_4
private theorem n1686_0_0j10 : SpanFeatureComponent (atomOwner ⟨1686,by decide⟩) 122 (⟨169751,276480,by decide,by decide⟩ : ℚ) (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1686_valid endpointValue1687_valid endpointPass1686_10
theorem atomReplay1686 : Numerics.SpanFeatureBounds (atomOwner ⟨1686,by decide⟩) (atomSpan ⟨1686,by decide⟩) (atomLeft ⟨1686,by decide⟩) (atomRight ⟨1686,by decide⟩) := by
  have hs : atomSpan ⟨1686,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1686,by decide⟩ = (⟨169751,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1686,by decide⟩ = (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1686_0_0j0
  · exact n1686_0_0j1
  · exact n1686_0_0j2
  · exact n1686_0_0j3
  · exact n1686_0_0j4
  · exact n1686_0_0j5
  · exact n1686_0_0j6
  · exact n1686_0_0j7
  · exact n1686_0_0j8
  · exact n1686_0_0j9
  · exact n1686_0_0j10
private theorem n1687_0_0j0 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t0
private theorem n1687_0_0j1 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t1
private theorem n1687_0_0j2 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t2
private theorem n1687_0_0j3 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t3
private theorem n1687_0_0j5 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t5
private theorem n1687_0_0j6 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1687_0_0v (fun _ => activeSpan122) n1687_0_0t6
private theorem n1687_0_0j7 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t7
private theorem n1687_0_0j8 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t8
private theorem n1687_0_0j9 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1687_0_0v (by simp) n1687_0_0t9
private theorem n1687_0_0j4 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1687_valid endpointValue1688_valid endpointPass1687_4
private theorem n1687_0_0j10 : SpanFeatureComponent (atomOwner ⟨1687,by decide⟩) 122 (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) (⟨128762653,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1687_valid endpointValue1688_valid endpointPass1687_10
theorem atomReplay1687 : Numerics.SpanFeatureBounds (atomOwner ⟨1687,by decide⟩) (atomSpan ⟨1687,by decide⟩) (atomLeft ⟨1687,by decide⟩) (atomRight ⟨1687,by decide⟩) := by
  have hs : atomSpan ⟨1687,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1687,by decide⟩ = (⟨27812368927,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1687,by decide⟩ = (⟨128762653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1687_0_0j0
  · exact n1687_0_0j1
  · exact n1687_0_0j2
  · exact n1687_0_0j3
  · exact n1687_0_0j4
  · exact n1687_0_0j5
  · exact n1687_0_0j6
  · exact n1687_0_0j7
  · exact n1687_0_0j8
  · exact n1687_0_0j9
  · exact n1687_0_0j10
private theorem n1688_0_0j0 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t0
private theorem n1688_0_0j1 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t1
private theorem n1688_0_0j2 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t2
private theorem n1688_0_0j3 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t3
private theorem n1688_0_0j5 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t5
private theorem n1688_0_0j6 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1688_0_0v (fun _ => activeSpan122) n1688_0_0t6
private theorem n1688_0_0j7 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t7
private theorem n1688_0_0j8 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t8
private theorem n1688_0_0j9 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1688_0_0v (by simp) n1688_0_0t9
private theorem n1688_0_0j4 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1688_valid endpointValue1689_valid endpointPass1688_4
private theorem n1688_0_0j10 : SpanFeatureComponent (atomOwner ⟨1688,by decide⟩) 122 (⟨128762653,209715200,by decide,by decide⟩ : ℚ) (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1688_valid endpointValue1689_valid endpointPass1688_10
theorem atomReplay1688 : Numerics.SpanFeatureBounds (atomOwner ⟨1688,by decide⟩) (atomSpan ⟨1688,by decide⟩) (atomLeft ⟨1688,by decide⟩) (atomRight ⟨1688,by decide⟩) := by
  have hs : atomSpan ⟨1688,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1688,by decide⟩ = (⟨128762653,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1688,by decide⟩ = (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1688_0_0j0
  · exact n1688_0_0j1
  · exact n1688_0_0j2
  · exact n1688_0_0j3
  · exact n1688_0_0j4
  · exact n1688_0_0j5
  · exact n1688_0_0j6
  · exact n1688_0_0j7
  · exact n1688_0_0j8
  · exact n1688_0_0j9
  · exact n1688_0_0j10
private theorem n1689_0_0j0 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t0
private theorem n1689_0_0j1 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t1
private theorem n1689_0_0j2 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t2
private theorem n1689_0_0j3 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t3
private theorem n1689_0_0j5 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t5
private theorem n1689_0_0j6 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1689_0_0v (fun _ => activeSpan122) n1689_0_0t6
private theorem n1689_0_0j7 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t7
private theorem n1689_0_0j8 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t8
private theorem n1689_0_0j9 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1689_0_0v (by simp) n1689_0_0t9
private theorem n1689_0_0j4 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1689_valid endpointValue1690_valid endpointPass1689_4
private theorem n1689_0_0j10 : SpanFeatureComponent (atomOwner ⟨1689,by decide⟩) 122 (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) (⟨434585287,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1689_valid endpointValue1690_valid endpointPass1689_10
theorem atomReplay1689 : Numerics.SpanFeatureBounds (atomOwner ⟨1689,by decide⟩) (atomSpan ⟨1689,by decide⟩) (atomLeft ⟨1689,by decide⟩) (atomRight ⟨1689,by decide⟩) := by
  have hs : atomSpan ⟨1689,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1689,by decide⟩ = (⟨27813096197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1689,by decide⟩ = (⟨434585287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1689_0_0j0
  · exact n1689_0_0j1
  · exact n1689_0_0j2
  · exact n1689_0_0j3
  · exact n1689_0_0j4
  · exact n1689_0_0j5
  · exact n1689_0_0j6
  · exact n1689_0_0j7
  · exact n1689_0_0j8
  · exact n1689_0_0j9
  · exact n1689_0_0j10
private theorem n1690_0_0j0 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t0
private theorem n1690_0_0j1 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t1
private theorem n1690_0_0j2 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t2
private theorem n1690_0_0j3 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t3
private theorem n1690_0_0j5 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t5
private theorem n1690_0_0j6 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1690_0_0v (fun _ => activeSpan122) n1690_0_0t6
private theorem n1690_0_0j7 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t7
private theorem n1690_0_0j8 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t8
private theorem n1690_0_0j9 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1690_0_0v (by simp) n1690_0_0t9
private theorem n1690_0_0j4 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1690_valid endpointValue1691_valid endpointPass1690_4
private theorem n1690_0_0j10 : SpanFeatureComponent (atomOwner ⟨1690,by decide⟩) 122 (⟨434585287,707788800,by decide,by decide⟩ : ℚ) (⟨206028293,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1690_valid endpointValue1691_valid endpointPass1690_10
theorem atomReplay1690 : Numerics.SpanFeatureBounds (atomOwner ⟨1690,by decide⟩) (atomSpan ⟨1690,by decide⟩) (atomLeft ⟨1690,by decide⟩) (atomRight ⟨1690,by decide⟩) := by
  have hs : atomSpan ⟨1690,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1690,by decide⟩ = (⟨434585287,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1690,by decide⟩ = (⟨206028293,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1690_0_0j0
  · exact n1690_0_0j1
  · exact n1690_0_0j2
  · exact n1690_0_0j3
  · exact n1690_0_0j4
  · exact n1690_0_0j5
  · exact n1690_0_0j6
  · exact n1690_0_0j7
  · exact n1690_0_0j8
  · exact n1690_0_0j9
  · exact n1690_0_0j10
private theorem n1691_0_0j0 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t0
private theorem n1691_0_0j1 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t1
private theorem n1691_0_0j2 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t2
private theorem n1691_0_0j3 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t3
private theorem n1691_0_0j5 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t5
private theorem n1691_0_0j6 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1691_0_0v (fun _ => activeSpan122) n1691_0_0t6
private theorem n1691_0_0j7 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t7
private theorem n1691_0_0j8 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t8
private theorem n1691_0_0j9 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1691_0_0v (by simp) n1691_0_0t9
private theorem n1691_0_0j4 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1691_valid endpointValue1692_valid endpointPass1691_4
private theorem n1691_0_0j10 : SpanFeatureComponent (atomOwner ⟨1691,by decide⟩) 122 (⟨206028293,335544320,by decide,by decide⟩ : ℚ) (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1691_valid endpointValue1692_valid endpointPass1691_10
theorem atomReplay1691 : Numerics.SpanFeatureBounds (atomOwner ⟨1691,by decide⟩) (atomSpan ⟨1691,by decide⟩) (atomLeft ⟨1691,by decide⟩) (atomRight ⟨1691,by decide⟩) := by
  have hs : atomSpan ⟨1691,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1691,by decide⟩ = (⟨206028293,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1691,by decide⟩ = (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1691_0_0j0
  · exact n1691_0_0j1
  · exact n1691_0_0j2
  · exact n1691_0_0j3
  · exact n1691_0_0j4
  · exact n1691_0_0j5
  · exact n1691_0_0j6
  · exact n1691_0_0j7
  · exact n1691_0_0j8
  · exact n1691_0_0j9
  · exact n1691_0_0j10
private theorem n1692_0_0j0 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t0
private theorem n1692_0_0j1 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t1
private theorem n1692_0_0j2 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t2
private theorem n1692_0_0j3 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t3
private theorem n1692_0_0j5 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t5
private theorem n1692_0_0j6 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1692_0_0v (fun _ => activeSpan122) n1692_0_0t6
private theorem n1692_0_0j7 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t7
private theorem n1692_0_0j8 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t8
private theorem n1692_0_0j9 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1692_0_0v (by simp) n1692_0_0t9
private theorem n1692_0_0j4 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1692_valid endpointValue1693_valid endpointPass1692_4
private theorem n1692_0_0j10 : SpanFeatureComponent (atomOwner ⟨1692,by decide⟩) 122 (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1692_valid endpointValue1693_valid endpointPass1692_10
theorem atomReplay1692 : Numerics.SpanFeatureBounds (atomOwner ⟨1692,by decide⟩) (atomSpan ⟨1692,by decide⟩) (atomLeft ⟨1692,by decide⟩) (atomRight ⟨1692,by decide⟩) := by
  have hs : atomSpan ⟨1692,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1692,by decide⟩ = (⟨3476772469,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1692,by decide⟩ = (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1692_0_0j0
  · exact n1692_0_0j1
  · exact n1692_0_0j2
  · exact n1692_0_0j3
  · exact n1692_0_0j4
  · exact n1692_0_0j5
  · exact n1692_0_0j6
  · exact n1692_0_0j7
  · exact n1692_0_0j8
  · exact n1692_0_0j9
  · exact n1692_0_0j10
private theorem n1693_0_0j0 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t0
private theorem n1693_0_0j1 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t1
private theorem n1693_0_0j2 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t2
private theorem n1693_0_0j3 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t3
private theorem n1693_0_0j5 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t5
private theorem n1693_0_0j6 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1693_0_0v (fun _ => activeSpan122) n1693_0_0t6
private theorem n1693_0_0j7 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t7
private theorem n1693_0_0j8 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t8
private theorem n1693_0_0j9 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1693_0_0v (by simp) n1693_0_0t9
private theorem n1693_0_0j4 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1693_valid endpointValue1694_valid endpointPass1693_4
private theorem n1693_0_0j10 : SpanFeatureComponent (atomOwner ⟨1693,by decide⟩) 122 (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) (⟨2012073,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1693_valid endpointValue1694_valid endpointPass1693_10
theorem atomReplay1693 : Numerics.SpanFeatureBounds (atomOwner ⟨1693,by decide⟩) (atomSpan ⟨1693,by decide⟩) (atomLeft ⟨1693,by decide⟩) (atomRight ⟨1693,by decide⟩) := by
  have hs : atomSpan ⟨1693,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1693,by decide⟩ = (⟨27814538953,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1693,by decide⟩ = (⟨2012073,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1693_0_0j0
  · exact n1693_0_0j1
  · exact n1693_0_0j2
  · exact n1693_0_0j3
  · exact n1693_0_0j4
  · exact n1693_0_0j5
  · exact n1693_0_0j6
  · exact n1693_0_0j7
  · exact n1693_0_0j8
  · exact n1693_0_0j9
  · exact n1693_0_0j10
private theorem n1694_0_0j0 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t0
private theorem n1694_0_0j1 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t1
private theorem n1694_0_0j2 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t2
private theorem n1694_0_0j3 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t3
private theorem n1694_0_0j5 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t5
private theorem n1694_0_0j6 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1694_0_0v (fun _ => activeSpan122) n1694_0_0t6
private theorem n1694_0_0j7 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t7
private theorem n1694_0_0j8 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t8
private theorem n1694_0_0j9 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1694_0_0v (by simp) n1694_0_0t9
private theorem n1694_0_0j4 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1694_valid endpointValue1695_valid endpointPass1694_4
private theorem n1694_0_0j10 : SpanFeatureComponent (atomOwner ⟨1694,by decide⟩) 122 (⟨2012073,3276800,by decide,by decide⟩ : ℚ) (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1694_valid endpointValue1695_valid endpointPass1694_10
theorem atomReplay1694 : Numerics.SpanFeatureBounds (atomOwner ⟨1694,by decide⟩) (atomSpan ⟨1694,by decide⟩) (atomLeft ⟨1694,by decide⟩) (atomRight ⟨1694,by decide⟩) := by
  have hs : atomSpan ⟨1694,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1694,by decide⟩ = (⟨2012073,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1694,by decide⟩ = (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1694_0_0j0
  · exact n1694_0_0j1
  · exact n1694_0_0j2
  · exact n1694_0_0j3
  · exact n1694_0_0j4
  · exact n1694_0_0j5
  · exact n1694_0_0j6
  · exact n1694_0_0j7
  · exact n1694_0_0j8
  · exact n1694_0_0j9
  · exact n1694_0_0j10
private theorem n1695_0_0j0 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t0
private theorem n1695_0_0j1 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t1
private theorem n1695_0_0j2 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t2
private theorem n1695_0_0j3 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t3
private theorem n1695_0_0j5 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t5
private theorem n1695_0_0j6 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1695_0_0v (fun _ => activeSpan122) n1695_0_0t6
private theorem n1695_0_0j7 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t7
private theorem n1695_0_0j8 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t8
private theorem n1695_0_0j9 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1695_0_0v (by simp) n1695_0_0t9
private theorem n1695_0_0j4 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1695_valid endpointValue1696_valid endpointPass1695_4
private theorem n1695_0_0j10 : SpanFeatureComponent (atomOwner ⟨1695,by decide⟩) 122 (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1695_valid endpointValue1696_valid endpointPass1695_10
theorem atomReplay1695 : Numerics.SpanFeatureBounds (atomOwner ⟨1695,by decide⟩) (atomSpan ⟨1695,by decide⟩) (atomLeft ⟨1695,by decide⟩) (atomRight ⟨1695,by decide⟩) := by
  have hs : atomSpan ⟨1695,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1695,by decide⟩ = (⟨27815254343,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1695,by decide⟩ = (⟨695390263,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1695_0_0j0
  · exact n1695_0_0j1
  · exact n1695_0_0j2
  · exact n1695_0_0j3
  · exact n1695_0_0j4
  · exact n1695_0_0j5
  · exact n1695_0_0j6
  · exact n1695_0_0j7
  · exact n1695_0_0j8
  · exact n1695_0_0j9
  · exact n1695_0_0j10

theorem replayPart52 : CoversIndices AtomReplayed 1664 1696 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1664 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1664
  · intro h
    exact atomReplay1665
  · intro h
    exact atomReplay1666
  · intro h
    exact atomReplay1667
  · intro h
    exact atomReplay1668
  · intro h
    exact atomReplay1669
  · intro h
    exact atomReplay1670
  · intro h
    exact atomReplay1671
  · intro h
    exact atomReplay1672
  · intro h
    exact atomReplay1673
  · intro h
    exact atomReplay1674
  · intro h
    exact atomReplay1675
  · intro h
    exact atomReplay1676
  · intro h
    exact atomReplay1677
  · intro h
    exact atomReplay1678
  · intro h
    exact atomReplay1679
  · intro h
    exact atomReplay1680
  · intro h
    exact atomReplay1681
  · intro h
    exact atomReplay1682
  · intro h
    exact atomReplay1683
  · intro h
    exact atomReplay1684
  · intro h
    exact atomReplay1685
  · intro h
    exact atomReplay1686
  · intro h
    exact atomReplay1687
  · intro h
    exact atomReplay1688
  · intro h
    exact atomReplay1689
  · intro h
    exact atomReplay1690
  · intro h
    exact atomReplay1691
  · intro h
    exact atomReplay1692
  · intro h
    exact atomReplay1693
  · intro h
    exact atomReplay1694
  · intro h
    exact atomReplay1695
end Frankl.CertificateFeature
