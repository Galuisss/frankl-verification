import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part050
import Frankl.CertificateFeatureReplay.Part048
import Frankl.CertificateActiveSets.Part030
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n1600_0_0j0 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t0
private theorem n1600_0_0j1 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t1
private theorem n1600_0_0j2 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t2
private theorem n1600_0_0j3 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t3
private theorem n1600_0_0j5 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t5
private theorem n1600_0_0j6 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1600_0_0v (fun _ => activeSpan122) n1600_0_0t6
private theorem n1600_0_0j7 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t7
private theorem n1600_0_0j8 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t8
private theorem n1600_0_0j9 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1600_0_0v (by simp) n1600_0_0t9
private theorem n1600_0_0j4 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1600_valid endpointValue1601_valid endpointPass1600_4
private theorem n1600_0_0j10 : SpanFeatureComponent (atomOwner ⟨1600,by decide⟩) 122 (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) (⟨205763531,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1600_valid endpointValue1601_valid endpointPass1600_10
theorem atomReplay1600 : Numerics.SpanFeatureBounds (atomOwner ⟨1600,by decide⟩) (atomSpan ⟨1600,by decide⟩) (atomLeft ⟨1600,by decide⟩) (atomRight ⟨1600,by decide⟩) := by
  have hs : atomSpan ⟨1600,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1600,by decide⟩ = (⟨3472206371,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1600,by decide⟩ = (⟨205763531,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1600_0_0j0
  · exact n1600_0_0j1
  · exact n1600_0_0j2
  · exact n1600_0_0j3
  · exact n1600_0_0j4
  · exact n1600_0_0j5
  · exact n1600_0_0j6
  · exact n1600_0_0j7
  · exact n1600_0_0j8
  · exact n1600_0_0j9
  · exact n1600_0_0j10
private theorem n1601_0_0j0 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t0
private theorem n1601_0_0j1 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t1
private theorem n1601_0_0j2 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t2
private theorem n1601_0_0j3 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t3
private theorem n1601_0_0j5 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t5
private theorem n1601_0_0j6 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1601_0_0v (fun _ => activeSpan122) n1601_0_0t6
private theorem n1601_0_0j7 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t7
private theorem n1601_0_0j8 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t8
private theorem n1601_0_0j9 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1601_0_0v (by simp) n1601_0_0t9
private theorem n1601_0_0j4 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1601_valid endpointValue1602_valid endpointPass1601_4
private theorem n1601_0_0j10 : SpanFeatureComponent (atomOwner ⟨1601,by decide⟩) 122 (⟨205763531,335544320,by decide,by decide⟩ : ℚ) (⟨434039093,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1601_valid endpointValue1602_valid endpointPass1601_10
theorem atomReplay1601 : Numerics.SpanFeatureBounds (atomOwner ⟨1601,by decide⟩) (atomSpan ⟨1601,by decide⟩) (atomLeft ⟨1601,by decide⟩) (atomRight ⟨1601,by decide⟩) := by
  have hs : atomSpan ⟨1601,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1601,by decide⟩ = (⟨205763531,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1601,by decide⟩ = (⟨434039093,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1601_0_0j0
  · exact n1601_0_0j1
  · exact n1601_0_0j2
  · exact n1601_0_0j3
  · exact n1601_0_0j4
  · exact n1601_0_0j5
  · exact n1601_0_0j6
  · exact n1601_0_0j7
  · exact n1601_0_0j8
  · exact n1601_0_0j9
  · exact n1601_0_0j10
private theorem n1602_0_0j0 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t0
private theorem n1602_0_0j1 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t1
private theorem n1602_0_0j2 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t2
private theorem n1602_0_0j3 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t3
private theorem n1602_0_0j5 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t5
private theorem n1602_0_0j6 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1602_0_0v (fun _ => activeSpan122) n1602_0_0t6
private theorem n1602_0_0j7 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t7
private theorem n1602_0_0j8 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t8
private theorem n1602_0_0j9 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1602_0_0v (by simp) n1602_0_0t9
private theorem n1602_0_0j4 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1602_valid endpointValue1603_valid endpointPass1602_4
private theorem n1602_0_0j10 : SpanFeatureComponent (atomOwner ⟨1602,by decide⟩) 122 (⟨434039093,707788800,by decide,by decide⟩ : ℚ) (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1602_valid endpointValue1603_valid endpointPass1602_10
theorem atomReplay1602 : Numerics.SpanFeatureBounds (atomOwner ⟨1602,by decide⟩) (atomSpan ⟨1602,by decide⟩) (atomLeft ⟨1602,by decide⟩) (atomRight ⟨1602,by decide⟩) := by
  have hs : atomSpan ⟨1602,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1602,by decide⟩ = (⟨434039093,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1602,by decide⟩ = (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1602_0_0j0
  · exact n1602_0_0j1
  · exact n1602_0_0j2
  · exact n1602_0_0j3
  · exact n1602_0_0j4
  · exact n1602_0_0j5
  · exact n1602_0_0j6
  · exact n1602_0_0j7
  · exact n1602_0_0j8
  · exact n1602_0_0j9
  · exact n1602_0_0j10
private theorem n1603_0_0j0 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t0
private theorem n1603_0_0j1 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t1
private theorem n1603_0_0j2 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t2
private theorem n1603_0_0j3 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t3
private theorem n1603_0_0j5 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t5
private theorem n1603_0_0j6 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1603_0_0v (fun _ => activeSpan122) n1603_0_0t6
private theorem n1603_0_0j7 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t7
private theorem n1603_0_0j8 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t8
private theorem n1603_0_0j9 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1603_0_0v (by simp) n1603_0_0t9
private theorem n1603_0_0j4 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1603_valid endpointValue1604_valid endpointPass1603_4
private theorem n1603_0_0j10 : SpanFeatureComponent (atomOwner ⟨1603,by decide⟩) 122 (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) (⟨128608107,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1603_valid endpointValue1604_valid endpointPass1603_10
theorem atomReplay1603 : Numerics.SpanFeatureBounds (atomOwner ⟨1603,by decide⟩) (atomSpan ⟨1603,by decide⟩) (atomLeft ⟨1603,by decide⟩) (atomRight ⟨1603,by decide⟩) := by
  have hs : atomSpan ⟨1603,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1603,by decide⟩ = (⟨27778926763,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1603,by decide⟩ = (⟨128608107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1603_0_0j0
  · exact n1603_0_0j1
  · exact n1603_0_0j2
  · exact n1603_0_0j3
  · exact n1603_0_0j4
  · exact n1603_0_0j5
  · exact n1603_0_0j6
  · exact n1603_0_0j7
  · exact n1603_0_0j8
  · exact n1603_0_0j9
  · exact n1603_0_0j10
private theorem n1604_0_0j0 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t0
private theorem n1604_0_0j1 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t1
private theorem n1604_0_0j2 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t2
private theorem n1604_0_0j3 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t3
private theorem n1604_0_0j5 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t5
private theorem n1604_0_0j6 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1604_0_0v (fun _ => activeSpan122) n1604_0_0t6
private theorem n1604_0_0j7 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t7
private theorem n1604_0_0j8 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t8
private theorem n1604_0_0j9 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1604_0_0v (by simp) n1604_0_0t9
private theorem n1604_0_0j4 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1604_valid endpointValue1605_valid endpointPass1604_4
private theorem n1604_0_0j10 : SpanFeatureComponent (atomOwner ⟨1604,by decide⟩) 122 (⟨128608107,209715200,by decide,by decide⟩ : ℚ) (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1604_valid endpointValue1605_valid endpointPass1604_10
theorem atomReplay1604 : Numerics.SpanFeatureBounds (atomOwner ⟨1604,by decide⟩) (atomSpan ⟨1604,by decide⟩) (atomLeft ⟨1604,by decide⟩) (atomRight ⟨1604,by decide⟩) := by
  have hs : atomSpan ⟨1604,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1604,by decide⟩ = (⟨128608107,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1604,by decide⟩ = (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1604_0_0j0
  · exact n1604_0_0j1
  · exact n1604_0_0j2
  · exact n1604_0_0j3
  · exact n1604_0_0j4
  · exact n1604_0_0j5
  · exact n1604_0_0j6
  · exact n1604_0_0j7
  · exact n1604_0_0j8
  · exact n1604_0_0j9
  · exact n1604_0_0j10
private theorem n1605_0_0j0 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t0
private theorem n1605_0_0j1 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t1
private theorem n1605_0_0j2 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t2
private theorem n1605_0_0j3 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t3
private theorem n1605_0_0j5 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t5
private theorem n1605_0_0j6 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1605_0_0v (fun _ => activeSpan122) n1605_0_0t6
private theorem n1605_0_0j7 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t7
private theorem n1605_0_0j8 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t8
private theorem n1605_0_0j9 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1605_0_0v (by simp) n1605_0_0t9
private theorem n1605_0_0j4 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1605_valid endpointValue1606_valid endpointPass1605_4
private theorem n1605_0_0j10 : SpanFeatureComponent (atomOwner ⟨1605,by decide⟩) 122 (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) (⟨271291,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1605_valid endpointValue1606_valid endpointPass1605_10
theorem atomReplay1605 : Numerics.SpanFeatureBounds (atomOwner ⟨1605,by decide⟩) (atomSpan ⟨1605,by decide⟩) (atomLeft ⟨1605,by decide⟩) (atomRight ⟨1605,by decide⟩) := by
  have hs : atomSpan ⟨1605,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1605,by decide⟩ = (⟨27779774993,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1605,by decide⟩ = (⟨271291,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1605_0_0j0
  · exact n1605_0_0j1
  · exact n1605_0_0j2
  · exact n1605_0_0j3
  · exact n1605_0_0j4
  · exact n1605_0_0j5
  · exact n1605_0_0j6
  · exact n1605_0_0j7
  · exact n1605_0_0j8
  · exact n1605_0_0j9
  · exact n1605_0_0j10
private theorem n1606_0_0j0 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t0
private theorem n1606_0_0j1 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t1
private theorem n1606_0_0j2 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t2
private theorem n1606_0_0j3 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t3
private theorem n1606_0_0j5 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t5
private theorem n1606_0_0j6 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1606_0_0v (fun _ => activeSpan122) n1606_0_0t6
private theorem n1606_0_0j7 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t7
private theorem n1606_0_0j8 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t8
private theorem n1606_0_0j9 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1606_0_0v (by simp) n1606_0_0t9
private theorem n1606_0_0j4 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1606_valid endpointValue1607_valid endpointPass1606_4
private theorem n1606_0_0j10 : SpanFeatureComponent (atomOwner ⟨1606,by decide⟩) 122 (⟨271291,442368,by decide,by decide⟩ : ℚ) (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1606_valid endpointValue1607_valid endpointPass1606_10
theorem atomReplay1606 : Numerics.SpanFeatureBounds (atomOwner ⟨1606,by decide⟩) (atomSpan ⟨1606,by decide⟩) (atomLeft ⟨1606,by decide⟩) (atomRight ⟨1606,by decide⟩) := by
  have hs : atomSpan ⟨1606,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1606,by decide⟩ = (⟨271291,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1606,by decide⟩ = (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1606_0_0j0
  · exact n1606_0_0j1
  · exact n1606_0_0j2
  · exact n1606_0_0j3
  · exact n1606_0_0j4
  · exact n1606_0_0j5
  · exact n1606_0_0j6
  · exact n1606_0_0j7
  · exact n1606_0_0j8
  · exact n1606_0_0j9
  · exact n1606_0_0j10
private theorem n1607_0_0j0 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t0
private theorem n1607_0_0j1 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t1
private theorem n1607_0_0j2 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t2
private theorem n1607_0_0j3 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t3
private theorem n1607_0_0j5 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t5
private theorem n1607_0_0j6 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1607_0_0v (fun _ => activeSpan122) n1607_0_0t6
private theorem n1607_0_0j7 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t7
private theorem n1607_0_0j8 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t8
private theorem n1607_0_0j9 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1607_0_0v (by simp) n1607_0_0t9
private theorem n1607_0_0j4 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1607_valid endpointValue1608_valid endpointPass1607_4
private theorem n1607_0_0j10 : SpanFeatureComponent (atomOwner ⟨1607,by decide⟩) 122 (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1607_valid endpointValue1608_valid endpointPass1607_10
theorem atomReplay1607 : Numerics.SpanFeatureBounds (atomOwner ⟨1607,by decide⟩) (atomSpan ⟨1607,by decide⟩) (atomLeft ⟨1607,by decide⟩) (atomRight ⟨1607,by decide⟩) := by
  have hs : atomSpan ⟨1607,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1607,by decide⟩ = (⟨1028911901,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1607,by decide⟩ = (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1607_0_0j0
  · exact n1607_0_0j1
  · exact n1607_0_0j2
  · exact n1607_0_0j3
  · exact n1607_0_0j4
  · exact n1607_0_0j5
  · exact n1607_0_0j6
  · exact n1607_0_0j7
  · exact n1607_0_0j8
  · exact n1607_0_0j9
  · exact n1607_0_0j10
private theorem n1608_0_0j0 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t0
private theorem n1608_0_0j1 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t1
private theorem n1608_0_0j2 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t2
private theorem n1608_0_0j3 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t3
private theorem n1608_0_0j5 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t5
private theorem n1608_0_0j6 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1608_0_0v (fun _ => activeSpan122) n1608_0_0t6
private theorem n1608_0_0j7 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t7
private theorem n1608_0_0j8 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t8
private theorem n1608_0_0j9 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1608_0_0v (by simp) n1608_0_0t9
private theorem n1608_0_0j4 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1608_valid endpointValue1609_valid endpointPass1608_4
private theorem n1608_0_0j10 : SpanFeatureComponent (atomOwner ⟨1608,by decide⟩) 122 (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1608_valid endpointValue1609_valid endpointPass1608_10
theorem atomReplay1608 : Numerics.SpanFeatureBounds (atomOwner ⟨1608,by decide⟩) (atomSpan ⟨1608,by decide⟩) (atomLeft ⟨1608,by decide⟩) (atomRight ⟨1608,by decide⟩) := by
  have hs : atomSpan ⟨1608,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1608,by decide⟩ = (⟨3472630471,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1608,by decide⟩ = (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1608_0_0j0
  · exact n1608_0_0j1
  · exact n1608_0_0j2
  · exact n1608_0_0j3
  · exact n1608_0_0j4
  · exact n1608_0_0j5
  · exact n1608_0_0j6
  · exact n1608_0_0j7
  · exact n1608_0_0j8
  · exact n1608_0_0j9
  · exact n1608_0_0j10
private theorem n1609_0_0j0 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t0
private theorem n1609_0_0j1 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t1
private theorem n1609_0_0j2 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t2
private theorem n1609_0_0j3 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t3
private theorem n1609_0_0j5 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t5
private theorem n1609_0_0j6 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1609_0_0v (fun _ => activeSpan122) n1609_0_0t6
private theorem n1609_0_0j7 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t7
private theorem n1609_0_0j8 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t8
private theorem n1609_0_0j9 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1609_0_0v (by simp) n1609_0_0t9
private theorem n1609_0_0j4 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1609_valid endpointValue1610_valid endpointPass1609_4
private theorem n1609_0_0j10 : SpanFeatureComponent (atomOwner ⟨1609,by decide⟩) 122 (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) (⟨16077481,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1609_valid endpointValue1610_valid endpointPass1609_10
theorem atomReplay1609 : Numerics.SpanFeatureBounds (atomOwner ⟨1609,by decide⟩) (atomSpan ⟨1609,by decide⟩) (atomLeft ⟨1609,by decide⟩) (atomRight ⟨1609,by decide⟩) := by
  have hs : atomSpan ⟨1609,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1609,by decide⟩ = (⟨27781465717,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1609,by decide⟩ = (⟨16077481,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1609_0_0j0
  · exact n1609_0_0j1
  · exact n1609_0_0j2
  · exact n1609_0_0j3
  · exact n1609_0_0j4
  · exact n1609_0_0j5
  · exact n1609_0_0j6
  · exact n1609_0_0j7
  · exact n1609_0_0j8
  · exact n1609_0_0j9
  · exact n1609_0_0j10
private theorem n1610_0_0j0 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t0
private theorem n1610_0_0j1 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t1
private theorem n1610_0_0j2 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t2
private theorem n1610_0_0j3 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t3
private theorem n1610_0_0j5 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t5
private theorem n1610_0_0j6 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1610_0_0v (fun _ => activeSpan122) n1610_0_0t6
private theorem n1610_0_0j7 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t7
private theorem n1610_0_0j8 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t8
private theorem n1610_0_0j9 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1610_0_0v (by simp) n1610_0_0t9
private theorem n1610_0_0j4 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1610_valid endpointValue1611_valid endpointPass1610_4
private theorem n1610_0_0j10 : SpanFeatureComponent (atomOwner ⟨1610,by decide⟩) 122 (⟨16077481,26214400,by decide,by decide⟩ : ℚ) (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1610_valid endpointValue1611_valid endpointPass1610_10
theorem atomReplay1610 : Numerics.SpanFeatureBounds (atomOwner ⟨1610,by decide⟩) (atomSpan ⟨1610,by decide⟩) (atomLeft ⟨1610,by decide⟩) (atomRight ⟨1610,by decide⟩) := by
  have hs : atomSpan ⟨1610,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1610,by decide⟩ = (⟨16077481,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1610,by decide⟩ = (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1610_0_0j0
  · exact n1610_0_0j1
  · exact n1610_0_0j2
  · exact n1610_0_0j3
  · exact n1610_0_0j4
  · exact n1610_0_0j5
  · exact n1610_0_0j6
  · exact n1610_0_0j7
  · exact n1610_0_0j8
  · exact n1610_0_0j9
  · exact n1610_0_0j10
private theorem n1611_0_0j0 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t0
private theorem n1611_0_0j1 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t1
private theorem n1611_0_0j2 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t2
private theorem n1611_0_0j3 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t3
private theorem n1611_0_0j5 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t5
private theorem n1611_0_0j6 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1611_0_0v (fun _ => activeSpan122) n1611_0_0t6
private theorem n1611_0_0j7 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t7
private theorem n1611_0_0j8 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t8
private theorem n1611_0_0j9 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1611_0_0v (by simp) n1611_0_0t9
private theorem n1611_0_0j4 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1611_valid endpointValue1612_valid endpointPass1611_4
private theorem n1611_0_0j10 : SpanFeatureComponent (atomOwner ⟨1611,by decide⟩) 122 (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1611_valid endpointValue1612_valid endpointPass1611_10
theorem atomReplay1611 : Numerics.SpanFeatureBounds (atomOwner ⟨1611,by decide⟩) (atomSpan ⟨1611,by decide⟩) (atomLeft ⟨1611,by decide⟩) (atomRight ⟨1611,by decide⟩) := by
  have hs : atomSpan ⟨1611,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1611,by decide⟩ = (⟨5556461623,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1611,by decide⟩ = (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1611_0_0j0
  · exact n1611_0_0j1
  · exact n1611_0_0j2
  · exact n1611_0_0j3
  · exact n1611_0_0j4
  · exact n1611_0_0j5
  · exact n1611_0_0j6
  · exact n1611_0_0j7
  · exact n1611_0_0j8
  · exact n1611_0_0j9
  · exact n1611_0_0j10
private theorem n1612_0_0j0 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t0
private theorem n1612_0_0j1 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t1
private theorem n1612_0_0j2 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t2
private theorem n1612_0_0j3 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t3
private theorem n1612_0_0j5 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t5
private theorem n1612_0_0j6 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1612_0_0v (fun _ => activeSpan122) n1612_0_0t6
private theorem n1612_0_0j7 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t7
private theorem n1612_0_0j8 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t8
private theorem n1612_0_0j9 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1612_0_0v (by simp) n1612_0_0t9
private theorem n1612_0_0j4 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1612_valid endpointValue1613_valid endpointPass1612_4
private theorem n1612_0_0j10 : SpanFeatureComponent (atomOwner ⟨1612,by decide⟩) 122 (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1612_valid endpointValue1613_valid endpointPass1612_10
theorem atomReplay1612 : Numerics.SpanFeatureBounds (atomOwner ⟨1612,by decide⟩) (atomSpan ⟨1612,by decide⟩) (atomLeft ⟨1612,by decide⟩) (atomRight ⟨1612,by decide⟩) := by
  have hs : atomSpan ⟨1612,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1612,by decide⟩ = (⟨3472841069,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1612,by decide⟩ = (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1612_0_0j0
  · exact n1612_0_0j1
  · exact n1612_0_0j2
  · exact n1612_0_0j3
  · exact n1612_0_0j4
  · exact n1612_0_0j5
  · exact n1612_0_0j6
  · exact n1612_0_0j7
  · exact n1612_0_0j8
  · exact n1612_0_0j9
  · exact n1612_0_0j10
private theorem n1613_0_0j0 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t0
private theorem n1613_0_0j1 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t1
private theorem n1613_0_0j2 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t2
private theorem n1613_0_0j3 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t3
private theorem n1613_0_0j5 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t5
private theorem n1613_0_0j6 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1613_0_0v (fun _ => activeSpan122) n1613_0_0t6
private theorem n1613_0_0j7 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t7
private theorem n1613_0_0j8 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t8
private theorem n1613_0_0j9 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1613_0_0v (by simp) n1613_0_0t9
private theorem n1613_0_0j4 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1613_valid endpointValue1614_valid endpointPass1613_4
private theorem n1613_0_0j10 : SpanFeatureComponent (atomOwner ⟨1613,by decide⟩) 122 (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) (⟨54264781,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1613_valid endpointValue1614_valid endpointPass1613_10
theorem atomReplay1613 : Numerics.SpanFeatureBounds (atomOwner ⟨1613,by decide⟩) (atomSpan ⟨1613,by decide⟩) (atomLeft ⟨1613,by decide⟩) (atomRight ⟨1613,by decide⟩) := by
  have hs : atomSpan ⟨1613,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1613,by decide⟩ = (⟨1029005499,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1613,by decide⟩ = (⟨54264781,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1613_0_0j0
  · exact n1613_0_0j1
  · exact n1613_0_0j2
  · exact n1613_0_0j3
  · exact n1613_0_0j4
  · exact n1613_0_0j5
  · exact n1613_0_0j6
  · exact n1613_0_0j7
  · exact n1613_0_0j8
  · exact n1613_0_0j9
  · exact n1613_0_0j10
private theorem n1614_0_0j0 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t0
private theorem n1614_0_0j1 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t1
private theorem n1614_0_0j2 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t2
private theorem n1614_0_0j3 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t3
private theorem n1614_0_0j5 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t5
private theorem n1614_0_0j6 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1614_0_0v (fun _ => activeSpan122) n1614_0_0t6
private theorem n1614_0_0j7 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t7
private theorem n1614_0_0j8 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t8
private theorem n1614_0_0j9 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1614_0_0v (by simp) n1614_0_0t9
private theorem n1614_0_0j4 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1614_valid endpointValue1615_valid endpointPass1614_4
private theorem n1614_0_0j10 : SpanFeatureComponent (atomOwner ⟨1614,by decide⟩) 122 (⟨54264781,88473600,by decide,by decide⟩ : ℚ) (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1614_valid endpointValue1615_valid endpointPass1614_10
theorem atomReplay1614 : Numerics.SpanFeatureBounds (atomOwner ⟨1614,by decide⟩) (atomSpan ⟨1614,by decide⟩) (atomLeft ⟨1614,by decide⟩) (atomRight ⟨1614,by decide⟩) := by
  have hs : atomSpan ⟨1614,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1614,by decide⟩ = (⟨54264781,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1614,by decide⟩ = (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1614_0_0j0
  · exact n1614_0_0j1
  · exact n1614_0_0j2
  · exact n1614_0_0j3
  · exact n1614_0_0j4
  · exact n1614_0_0j5
  · exact n1614_0_0j6
  · exact n1614_0_0j7
  · exact n1614_0_0j8
  · exact n1614_0_0j9
  · exact n1614_0_0j10
private theorem n1615_0_0j0 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t0
private theorem n1615_0_0j1 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t1
private theorem n1615_0_0j2 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t2
private theorem n1615_0_0j3 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t3
private theorem n1615_0_0j5 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t5
private theorem n1615_0_0j6 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1615_0_0v (fun _ => activeSpan122) n1615_0_0t6
private theorem n1615_0_0j7 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t7
private theorem n1615_0_0j8 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t8
private theorem n1615_0_0j9 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1615_0_0v (by simp) n1615_0_0t9
private theorem n1615_0_0j4 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1615_valid endpointValue1616_valid endpointPass1615_4
private theorem n1615_0_0j10 : SpanFeatureComponent (atomOwner ⟨1615,by decide⟩) 122 (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) (⟨25726301,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1615_valid endpointValue1616_valid endpointPass1615_10
theorem atomReplay1615 : Numerics.SpanFeatureBounds (atomOwner ⟨1615,by decide⟩) (atomSpan ⟨1615,by decide⟩) (atomLeft ⟨1615,by decide⟩) (atomRight ⟨1615,by decide⟩) := by
  have hs : atomSpan ⟨1615,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1615,by decide⟩ = (⟨27783986743,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1615,by decide⟩ = (⟨25726301,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1615_0_0j0
  · exact n1615_0_0j1
  · exact n1615_0_0j2
  · exact n1615_0_0j3
  · exact n1615_0_0j4
  · exact n1615_0_0j5
  · exact n1615_0_0j6
  · exact n1615_0_0j7
  · exact n1615_0_0j8
  · exact n1615_0_0j9
  · exact n1615_0_0j10
private theorem n1616_0_0j0 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t0
private theorem n1616_0_0j1 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t1
private theorem n1616_0_0j2 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t2
private theorem n1616_0_0j3 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t3
private theorem n1616_0_0j5 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t5
private theorem n1616_0_0j6 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1616_0_0v (fun _ => activeSpan122) n1616_0_0t6
private theorem n1616_0_0j7 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t7
private theorem n1616_0_0j8 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t8
private theorem n1616_0_0j9 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1616_0_0v (by simp) n1616_0_0t9
private theorem n1616_0_0j4 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1616_valid endpointValue1617_valid endpointPass1616_4
private theorem n1616_0_0j10 : SpanFeatureComponent (atomOwner ⟨1616,by decide⟩) 122 (⟨25726301,41943040,by decide,by decide⟩ : ℚ) (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1616_valid endpointValue1617_valid endpointPass1616_10
theorem atomReplay1616 : Numerics.SpanFeatureBounds (atomOwner ⟨1616,by decide⟩) (atomSpan ⟨1616,by decide⟩) (atomLeft ⟨1616,by decide⟩) (atomRight ⟨1616,by decide⟩) := by
  have hs : atomSpan ⟨1616,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1616,by decide⟩ = (⟨25726301,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1616,by decide⟩ = (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1616_0_0j0
  · exact n1616_0_0j1
  · exact n1616_0_0j2
  · exact n1616_0_0j3
  · exact n1616_0_0j4
  · exact n1616_0_0j5
  · exact n1616_0_0j6
  · exact n1616_0_0j7
  · exact n1616_0_0j8
  · exact n1616_0_0j9
  · exact n1616_0_0j10
private theorem n1617_0_0j0 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t0
private theorem n1617_0_0j1 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t1
private theorem n1617_0_0j2 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t2
private theorem n1617_0_0j3 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t3
private theorem n1617_0_0j5 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t5
private theorem n1617_0_0j6 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1617_0_0v (fun _ => activeSpan122) n1617_0_0t6
private theorem n1617_0_0j7 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t7
private theorem n1617_0_0j8 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t8
private theorem n1617_0_0j9 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1617_0_0v (by simp) n1617_0_0t9
private theorem n1617_0_0j4 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1617_valid endpointValue1618_valid endpointPass1617_4
private theorem n1617_0_0j10 : SpanFeatureComponent (atomOwner ⟨1617,by decide⟩) 122 (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) (⟨434144377,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1617_valid endpointValue1618_valid endpointPass1617_10
theorem atomReplay1617 : Numerics.SpanFeatureBounds (atomOwner ⟨1617,by decide⟩) (atomSpan ⟨1617,by decide⟩) (atomLeft ⟨1617,by decide⟩) (atomRight ⟨1617,by decide⟩) := by
  have hs : atomSpan ⟨1617,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1617,by decide⟩ = (⟨27784822877,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1617,by decide⟩ = (⟨434144377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1617_0_0j0
  · exact n1617_0_0j1
  · exact n1617_0_0j2
  · exact n1617_0_0j3
  · exact n1617_0_0j4
  · exact n1617_0_0j5
  · exact n1617_0_0j6
  · exact n1617_0_0j7
  · exact n1617_0_0j8
  · exact n1617_0_0j9
  · exact n1617_0_0j10
private theorem n1618_0_0j0 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t0
private theorem n1618_0_0j1 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t1
private theorem n1618_0_0j2 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t2
private theorem n1618_0_0j3 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t3
private theorem n1618_0_0j5 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t5
private theorem n1618_0_0j6 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1618_0_0v (fun _ => activeSpan122) n1618_0_0t6
private theorem n1618_0_0j7 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t7
private theorem n1618_0_0j8 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t8
private theorem n1618_0_0j9 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1618_0_0v (by simp) n1618_0_0t9
private theorem n1618_0_0j4 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1618_valid endpointValue1619_valid endpointPass1618_4
private theorem n1618_0_0j10 : SpanFeatureComponent (atomOwner ⟨1618,by decide⟩) 122 (⟨434144377,707788800,by decide,by decide⟩ : ℚ) (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1618_valid endpointValue1619_valid endpointPass1618_10
theorem atomReplay1618 : Numerics.SpanFeatureBounds (atomOwner ⟨1618,by decide⟩) (atomSpan ⟨1618,by decide⟩) (atomLeft ⟨1618,by decide⟩) (atomRight ⟨1618,by decide⟩) := by
  have hs : atomSpan ⟨1618,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1618,by decide⟩ = (⟨434144377,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1618,by decide⟩ = (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1618_0_0j0
  · exact n1618_0_0j1
  · exact n1618_0_0j2
  · exact n1618_0_0j3
  · exact n1618_0_0j4
  · exact n1618_0_0j5
  · exact n1618_0_0j6
  · exact n1618_0_0j7
  · exact n1618_0_0j8
  · exact n1618_0_0j9
  · exact n1618_0_0j10
private theorem n1619_0_0j0 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t0
private theorem n1619_0_0j1 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t1
private theorem n1619_0_0j2 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t2
private theorem n1619_0_0j3 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t3
private theorem n1619_0_0j5 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t5
private theorem n1619_0_0j6 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1619_0_0v (fun _ => activeSpan122) n1619_0_0t6
private theorem n1619_0_0j7 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t7
private theorem n1619_0_0j8 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t8
private theorem n1619_0_0j9 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1619_0_0v (by simp) n1619_0_0t9
private theorem n1619_0_0j4 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1619_valid endpointValue1620_valid endpointPass1619_4
private theorem n1619_0_0j10 : SpanFeatureComponent (atomOwner ⟨1619,by decide⟩) 122 (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1619_valid endpointValue1620_valid endpointPass1619_10
theorem atomReplay1619 : Numerics.SpanFeatureBounds (atomOwner ⟨1619,by decide⟩) (atomSpan ⟨1619,by decide⟩) (atomLeft ⟨1619,by decide⟩) (atomRight ⟨1619,by decide⟩) := by
  have hs : atomSpan ⟨1619,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1619,by decide⟩ = (⟨1029098401,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1619,by decide⟩ = (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1619_0_0j0
  · exact n1619_0_0j1
  · exact n1619_0_0j2
  · exact n1619_0_0j3
  · exact n1619_0_0j4
  · exact n1619_0_0j5
  · exact n1619_0_0j6
  · exact n1619_0_0j7
  · exact n1619_0_0j8
  · exact n1619_0_0j9
  · exact n1619_0_0j10
private theorem n1620_0_0j0 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t0
private theorem n1620_0_0j1 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t1
private theorem n1620_0_0j2 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t2
private theorem n1620_0_0j3 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t3
private theorem n1620_0_0j5 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t5
private theorem n1620_0_0j6 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1620_0_0v (fun _ => activeSpan122) n1620_0_0t6
private theorem n1620_0_0j7 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t7
private theorem n1620_0_0j8 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t8
private theorem n1620_0_0j9 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1620_0_0v (by simp) n1620_0_0t9
private theorem n1620_0_0j4 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1620_valid endpointValue1621_valid endpointPass1620_4
private theorem n1620_0_0j10 : SpanFeatureComponent (atomOwner ⟨1620,by decide⟩) 122 (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1620_valid endpointValue1621_valid endpointPass1620_10
theorem atomReplay1620 : Numerics.SpanFeatureBounds (atomOwner ⟨1620,by decide⟩) (atomSpan ⟨1620,by decide⟩) (atomLeft ⟨1620,by decide⟩) (atomRight ⟨1620,by decide⟩) := by
  have hs : atomSpan ⟨1620,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1620,by decide⟩ = (⟨3473259121,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1620,by decide⟩ = (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1620_0_0j0
  · exact n1620_0_0j1
  · exact n1620_0_0j2
  · exact n1620_0_0j3
  · exact n1620_0_0j4
  · exact n1620_0_0j5
  · exact n1620_0_0j6
  · exact n1620_0_0j7
  · exact n1620_0_0j8
  · exact n1620_0_0j9
  · exact n1620_0_0j10
private theorem n1621_0_0j0 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t0
private theorem n1621_0_0j1 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t1
private theorem n1621_0_0j2 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t2
private theorem n1621_0_0j3 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t3
private theorem n1621_0_0j5 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t5
private theorem n1621_0_0j6 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1621_0_0v (fun _ => activeSpan122) n1621_0_0t6
private theorem n1621_0_0j7 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t7
private theorem n1621_0_0j8 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t8
private theorem n1621_0_0j9 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1621_0_0v (by simp) n1621_0_0t9
private theorem n1621_0_0j4 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1621_valid endpointValue1622_valid endpointPass1621_4
private theorem n1621_0_0j10 : SpanFeatureComponent (atomOwner ⟨1621,by decide⟩) 122 (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) (⟨31407,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1621_valid endpointValue1622_valid endpointPass1621_10
theorem atomReplay1621 : Numerics.SpanFeatureBounds (atomOwner ⟨1621,by decide⟩) (atomSpan ⟨1621,by decide⟩) (atomLeft ⟨1621,by decide⟩) (atomRight ⟨1621,by decide⟩) := by
  have hs : atomSpan ⟨1621,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1621,by decide⟩ = (⟨5557297709,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1621,by decide⟩ = (⟨31407,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1621_0_0j0
  · exact n1621_0_0j1
  · exact n1621_0_0j2
  · exact n1621_0_0j3
  · exact n1621_0_0j4
  · exact n1621_0_0j5
  · exact n1621_0_0j6
  · exact n1621_0_0j7
  · exact n1621_0_0j8
  · exact n1621_0_0j9
  · exact n1621_0_0j10
private theorem n1622_0_0j0 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t0
private theorem n1622_0_0j1 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t1
private theorem n1622_0_0j2 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t2
private theorem n1622_0_0j3 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t3
private theorem n1622_0_0j5 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t5
private theorem n1622_0_0j6 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1622_0_0v (fun _ => activeSpan122) n1622_0_0t6
private theorem n1622_0_0j7 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t7
private theorem n1622_0_0j8 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t8
private theorem n1622_0_0j9 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1622_0_0v (by simp) n1622_0_0t9
private theorem n1622_0_0j4 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1622_valid endpointValue1623_valid endpointPass1622_4
private theorem n1622_0_0j10 : SpanFeatureComponent (atomOwner ⟨1622,by decide⟩) 122 (⟨31407,51200,by decide,by decide⟩ : ℚ) (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1622_valid endpointValue1623_valid endpointPass1622_10
theorem atomReplay1622 : Numerics.SpanFeatureBounds (atomOwner ⟨1622,by decide⟩) (atomSpan ⟨1622,by decide⟩) (atomLeft ⟨1622,by decide⟩) (atomRight ⟨1622,by decide⟩) := by
  have hs : atomSpan ⟨1622,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1622,by decide⟩ = (⟨31407,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1622,by decide⟩ = (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1622_0_0j0
  · exact n1622_0_0j1
  · exact n1622_0_0j2
  · exact n1622_0_0j3
  · exact n1622_0_0j4
  · exact n1622_0_0j5
  · exact n1622_0_0j6
  · exact n1622_0_0j7
  · exact n1622_0_0j8
  · exact n1622_0_0j9
  · exact n1622_0_0j10
private theorem n1623_0_0j0 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t0
private theorem n1623_0_0j1 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t1
private theorem n1623_0_0j2 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t2
private theorem n1623_0_0j3 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t3
private theorem n1623_0_0j5 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t5
private theorem n1623_0_0j6 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1623_0_0v (fun _ => activeSpan122) n1623_0_0t6
private theorem n1623_0_0j7 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t7
private theorem n1623_0_0j8 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t8
private theorem n1623_0_0j9 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1623_0_0v (by simp) n1623_0_0t9
private theorem n1623_0_0j4 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1623_valid endpointValue1624_valid endpointPass1623_4
private theorem n1623_0_0j10 : SpanFeatureComponent (atomOwner ⟨1623,by decide⟩) 122 (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1623_valid endpointValue1624_valid endpointPass1623_10
theorem atomReplay1623 : Numerics.SpanFeatureBounds (atomOwner ⟨1623,by decide⟩) (atomSpan ⟨1623,by decide⟩) (atomLeft ⟨1623,by decide⟩) (atomRight ⟨1623,by decide⟩) := by
  have hs : atomSpan ⟨1623,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1623,by decide⟩ = (⟨27787317983,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1623,by decide⟩ = (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1623_0_0j0
  · exact n1623_0_0j1
  · exact n1623_0_0j2
  · exact n1623_0_0j3
  · exact n1623_0_0j4
  · exact n1623_0_0j5
  · exact n1623_0_0j6
  · exact n1623_0_0j7
  · exact n1623_0_0j8
  · exact n1623_0_0j9
  · exact n1623_0_0j10
private theorem n1624_0_0j0 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t0
private theorem n1624_0_0j1 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t1
private theorem n1624_0_0j2 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t2
private theorem n1624_0_0j3 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t3
private theorem n1624_0_0j5 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t5
private theorem n1624_0_0j6 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1624_0_0v (fun _ => activeSpan122) n1624_0_0t6
private theorem n1624_0_0j7 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t7
private theorem n1624_0_0j8 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t8
private theorem n1624_0_0j9 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1624_0_0v (by simp) n1624_0_0t9
private theorem n1624_0_0j4 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1624_valid endpointValue1625_valid endpointPass1624_4
private theorem n1624_0_0j10 : SpanFeatureComponent (atomOwner ⟨1624,by decide⟩) 122 (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1624_valid endpointValue1625_valid endpointPass1624_10
theorem atomReplay1624 : Numerics.SpanFeatureBounds (atomOwner ⟨1624,by decide⟩) (atomSpan ⟨1624,by decide⟩) (atomLeft ⟨1624,by decide⟩) (atomRight ⟨1624,by decide⟩) := by
  have hs : atomSpan ⟨1624,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1624,by decide⟩ = (⟨3473466479,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1624,by decide⟩ = (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1624_0_0j0
  · exact n1624_0_0j1
  · exact n1624_0_0j2
  · exact n1624_0_0j3
  · exact n1624_0_0j4
  · exact n1624_0_0j5
  · exact n1624_0_0j6
  · exact n1624_0_0j7
  · exact n1624_0_0j8
  · exact n1624_0_0j9
  · exact n1624_0_0j10
private theorem n1625_0_0j0 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t0
private theorem n1625_0_0j1 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t1
private theorem n1625_0_0j2 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t2
private theorem n1625_0_0j3 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t3
private theorem n1625_0_0j5 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t5
private theorem n1625_0_0j6 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1625_0_0v (fun _ => activeSpan122) n1625_0_0t6
private theorem n1625_0_0j7 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t7
private theorem n1625_0_0j8 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t8
private theorem n1625_0_0j9 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1625_0_0v (by simp) n1625_0_0t9
private theorem n1625_0_0j4 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1625_valid endpointValue1626_valid endpointPass1625_4
private theorem n1625_0_0j10 : SpanFeatureComponent (atomOwner ⟨1625,by decide⟩) 122 (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) (⟨86839243,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1625_valid endpointValue1626_valid endpointPass1625_10
theorem atomReplay1625 : Numerics.SpanFeatureBounds (atomOwner ⟨1625,by decide⟩) (atomSpan ⟨1625,by decide⟩) (atomLeft ⟨1625,by decide⟩) (atomRight ⟨1625,by decide⟩) := by
  have hs : atomSpan ⟨1625,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1625,by decide⟩ = (⟨1029190559,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1625,by decide⟩ = (⟨86839243,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1625_0_0j0
  · exact n1625_0_0j1
  · exact n1625_0_0j2
  · exact n1625_0_0j3
  · exact n1625_0_0j4
  · exact n1625_0_0j5
  · exact n1625_0_0j6
  · exact n1625_0_0j7
  · exact n1625_0_0j8
  · exact n1625_0_0j9
  · exact n1625_0_0j10
private theorem n1626_0_0j0 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t0
private theorem n1626_0_0j1 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t1
private theorem n1626_0_0j2 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t2
private theorem n1626_0_0j3 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t3
private theorem n1626_0_0j5 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t5
private theorem n1626_0_0j6 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1626_0_0v (fun _ => activeSpan122) n1626_0_0t6
private theorem n1626_0_0j7 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t7
private theorem n1626_0_0j8 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t8
private theorem n1626_0_0j9 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1626_0_0v (by simp) n1626_0_0t9
private theorem n1626_0_0j4 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1626_valid endpointValue1627_valid endpointPass1626_4
private theorem n1626_0_0j10 : SpanFeatureComponent (atomOwner ⟨1626,by decide⟩) 122 (⟨86839243,141557760,by decide,by decide⟩ : ℚ) (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1626_valid endpointValue1627_valid endpointPass1626_10
theorem atomReplay1626 : Numerics.SpanFeatureBounds (atomOwner ⟨1626,by decide⟩) (atomSpan ⟨1626,by decide⟩) (atomLeft ⟨1626,by decide⟩) (atomRight ⟨1626,by decide⟩) := by
  have hs : atomSpan ⟨1626,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1626,by decide⟩ = (⟨86839243,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1626,by decide⟩ = (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1626_0_0j0
  · exact n1626_0_0j1
  · exact n1626_0_0j2
  · exact n1626_0_0j3
  · exact n1626_0_0j4
  · exact n1626_0_0j5
  · exact n1626_0_0j6
  · exact n1626_0_0j7
  · exact n1626_0_0j8
  · exact n1626_0_0j9
  · exact n1626_0_0j10
private theorem n1627_0_0j0 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t0
private theorem n1627_0_0j1 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t1
private theorem n1627_0_0j2 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t2
private theorem n1627_0_0j3 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t3
private theorem n1627_0_0j5 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t5
private theorem n1627_0_0j6 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1627_0_0v (fun _ => activeSpan122) n1627_0_0t6
private theorem n1627_0_0j7 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t7
private theorem n1627_0_0j8 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t8
private theorem n1627_0_0j9 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1627_0_0v (by simp) n1627_0_0t9
private theorem n1627_0_0j4 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1627_valid endpointValue1628_valid endpointPass1627_4
private theorem n1627_0_0j10 : SpanFeatureComponent (atomOwner ⟨1627,by decide⟩) 122 (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) (⟨128654543,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1627_valid endpointValue1628_valid endpointPass1627_10
theorem atomReplay1627 : Numerics.SpanFeatureBounds (atomOwner ⟨1627,by decide⟩) (atomSpan ⟨1627,by decide⟩) (atomLeft ⟨1627,by decide⟩) (atomRight ⟨1627,by decide⟩) := by
  have hs : atomSpan ⟨1627,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1627,by decide⟩ = (⟨27788969827,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1627,by decide⟩ = (⟨128654543,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1627_0_0j0
  · exact n1627_0_0j1
  · exact n1627_0_0j2
  · exact n1627_0_0j3
  · exact n1627_0_0j4
  · exact n1627_0_0j5
  · exact n1627_0_0j6
  · exact n1627_0_0j7
  · exact n1627_0_0j8
  · exact n1627_0_0j9
  · exact n1627_0_0j10
private theorem n1628_0_0j0 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t0
private theorem n1628_0_0j1 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t1
private theorem n1628_0_0j2 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t2
private theorem n1628_0_0j3 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t3
private theorem n1628_0_0j5 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t5
private theorem n1628_0_0j6 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1628_0_0v (fun _ => activeSpan122) n1628_0_0t6
private theorem n1628_0_0j7 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t7
private theorem n1628_0_0j8 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t8
private theorem n1628_0_0j9 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1628_0_0v (by simp) n1628_0_0t9
private theorem n1628_0_0j4 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1628_valid endpointValue1629_valid endpointPass1628_4
private theorem n1628_0_0j10 : SpanFeatureComponent (atomOwner ⟨1628,by decide⟩) 122 (⟨128654543,209715200,by decide,by decide⟩ : ℚ) (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1628_valid endpointValue1629_valid endpointPass1628_10
theorem atomReplay1628 : Numerics.SpanFeatureBounds (atomOwner ⟨1628,by decide⟩) (atomSpan ⟨1628,by decide⟩) (atomLeft ⟨1628,by decide⟩) (atomRight ⟨1628,by decide⟩) := by
  have hs : atomSpan ⟨1628,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1628,by decide⟩ = (⟨128654543,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1628,by decide⟩ = (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1628_0_0j0
  · exact n1628_0_0j1
  · exact n1628_0_0j2
  · exact n1628_0_0j3
  · exact n1628_0_0j4
  · exact n1628_0_0j5
  · exact n1628_0_0j6
  · exact n1628_0_0j7
  · exact n1628_0_0j8
  · exact n1628_0_0j9
  · exact n1628_0_0j10
private theorem n1629_0_0j0 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t0
private theorem n1629_0_0j1 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t1
private theorem n1629_0_0j2 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t2
private theorem n1629_0_0j3 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t3
private theorem n1629_0_0j5 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t5
private theorem n1629_0_0j6 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1629_0_0v (fun _ => activeSpan122) n1629_0_0t6
private theorem n1629_0_0j7 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t7
private theorem n1629_0_0j8 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t8
private theorem n1629_0_0j9 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1629_0_0v (by simp) n1629_0_0t9
private theorem n1629_0_0j4 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1629_valid endpointValue1630_valid endpointPass1629_4
private theorem n1629_0_0j10 : SpanFeatureComponent (atomOwner ⟨1629,by decide⟩) 122 (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) (⟨54277739,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1629_valid endpointValue1630_valid endpointPass1629_10
theorem atomReplay1629 : Numerics.SpanFeatureBounds (atomOwner ⟨1629,by decide⟩) (atomSpan ⟨1629,by decide⟩) (atomLeft ⟨1629,by decide⟩) (atomRight ⟨1629,by decide⟩) := by
  have hs : atomSpan ⟨1629,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1629,by decide⟩ = (⟨27789792137,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1629,by decide⟩ = (⟨54277739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1629_0_0j0
  · exact n1629_0_0j1
  · exact n1629_0_0j2
  · exact n1629_0_0j3
  · exact n1629_0_0j4
  · exact n1629_0_0j5
  · exact n1629_0_0j6
  · exact n1629_0_0j7
  · exact n1629_0_0j8
  · exact n1629_0_0j9
  · exact n1629_0_0j10
private theorem n1630_0_0j0 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t0
private theorem n1630_0_0j1 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t1
private theorem n1630_0_0j2 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t2
private theorem n1630_0_0j3 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t3
private theorem n1630_0_0j5 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t5
private theorem n1630_0_0j6 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1630_0_0v (fun _ => activeSpan122) n1630_0_0t6
private theorem n1630_0_0j7 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t7
private theorem n1630_0_0j8 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t8
private theorem n1630_0_0j9 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1630_0_0v (by simp) n1630_0_0t9
private theorem n1630_0_0j4 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1630_valid endpointValue1631_valid endpointPass1630_4
private theorem n1630_0_0j10 : SpanFeatureComponent (atomOwner ⟨1630,by decide⟩) 122 (⟨54277739,88473600,by decide,by decide⟩ : ℚ) (⟨41171277,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1630_valid endpointValue1631_valid endpointPass1630_10
theorem atomReplay1630 : Numerics.SpanFeatureBounds (atomOwner ⟨1630,by decide⟩) (atomSpan ⟨1630,by decide⟩) (atomLeft ⟨1630,by decide⟩) (atomRight ⟨1630,by decide⟩) := by
  have hs : atomSpan ⟨1630,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1630,by decide⟩ = (⟨54277739,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1630,by decide⟩ = (⟨41171277,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1630_0_0j0
  · exact n1630_0_0j1
  · exact n1630_0_0j2
  · exact n1630_0_0j3
  · exact n1630_0_0j4
  · exact n1630_0_0j5
  · exact n1630_0_0j6
  · exact n1630_0_0j7
  · exact n1630_0_0j8
  · exact n1630_0_0j9
  · exact n1630_0_0j10
private theorem n1631_0_0j0 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t0
private theorem n1631_0_0j1 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t1
private theorem n1631_0_0j2 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t2
private theorem n1631_0_0j3 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t3
private theorem n1631_0_0j5 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t5
private theorem n1631_0_0j6 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes122) n1631_0_0v (fun _ => activeSpan122) n1631_0_0t6
private theorem n1631_0_0j7 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t7
private theorem n1631_0_0j8 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t8
private theorem n1631_0_0j9 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n1631_0_0v (by simp) n1631_0_0t9
private theorem n1631_0_0j4 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion129.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue1631_valid endpointValue1632_valid endpointPass1631_4
private theorem n1631_0_0j10 : SpanFeatureComponent (atomOwner ⟨1631,by decide⟩) 122 (⟨41171277,67108864,by decide,by decide⟩ : ℚ) (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion377.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue1631_valid endpointValue1632_valid endpointPass1631_10
theorem atomReplay1631 : Numerics.SpanFeatureBounds (atomOwner ⟨1631,by decide⟩) (atomSpan ⟨1631,by decide⟩) (atomLeft ⟨1631,by decide⟩) (atomRight ⟨1631,by decide⟩) := by
  have hs : atomSpan ⟨1631,by decide⟩ = 122 := by decide +kernel
  have hl : atomLeft ⟨1631,by decide⟩ = (⟨41171277,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨1631,by decide⟩ = (⟨3473877619,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n1631_0_0j0
  · exact n1631_0_0j1
  · exact n1631_0_0j2
  · exact n1631_0_0j3
  · exact n1631_0_0j4
  · exact n1631_0_0j5
  · exact n1631_0_0j6
  · exact n1631_0_0j7
  · exact n1631_0_0j8
  · exact n1631_0_0j9
  · exact n1631_0_0j10

theorem replayPart50 : CoversIndices AtomReplayed 1600 1632 := by
  refine coversIndices_of_fin (P := AtomReplayed) 1600 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay1600
  · intro h
    exact atomReplay1601
  · intro h
    exact atomReplay1602
  · intro h
    exact atomReplay1603
  · intro h
    exact atomReplay1604
  · intro h
    exact atomReplay1605
  · intro h
    exact atomReplay1606
  · intro h
    exact atomReplay1607
  · intro h
    exact atomReplay1608
  · intro h
    exact atomReplay1609
  · intro h
    exact atomReplay1610
  · intro h
    exact atomReplay1611
  · intro h
    exact atomReplay1612
  · intro h
    exact atomReplay1613
  · intro h
    exact atomReplay1614
  · intro h
    exact atomReplay1615
  · intro h
    exact atomReplay1616
  · intro h
    exact atomReplay1617
  · intro h
    exact atomReplay1618
  · intro h
    exact atomReplay1619
  · intro h
    exact atomReplay1620
  · intro h
    exact atomReplay1621
  · intro h
    exact atomReplay1622
  · intro h
    exact atomReplay1623
  · intro h
    exact atomReplay1624
  · intro h
    exact atomReplay1625
  · intro h
    exact atomReplay1626
  · intro h
    exact atomReplay1627
  · intro h
    exact atomReplay1628
  · intro h
    exact atomReplay1629
  · intro h
    exact atomReplay1630
  · intro h
    exact atomReplay1631
end Frankl.CertificateFeature
