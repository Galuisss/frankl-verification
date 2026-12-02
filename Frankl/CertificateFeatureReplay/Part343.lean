import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part343
import Frankl.CertificateFeatureReplay.Part341
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part050
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10976_0_0j0 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t0
private theorem n10976_0_0j1 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t1
private theorem n10976_0_0j2 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t2
private theorem n10976_0_0j3 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t3
private theorem n10976_0_0j5 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t5
private theorem n10976_0_0j6 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10976_0_0v (fun _ => activeSpan138) n10976_0_0t6
private theorem n10976_0_0j7 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t7
private theorem n10976_0_0j8 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t8
private theorem n10976_0_0j9 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10976_0_0v (by simp) n10976_0_0t9
private theorem n10976_0_0j4 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10976_valid endpointValue10977_valid endpointPass10976_4
private theorem n10976_0_0j10 : SpanFeatureComponent (atomOwner ⟨10976,by decide⟩) 138 (⟨3733,5400,by decide,by decide⟩ : ℚ) (⟨144978989,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10976_valid endpointValue10977_valid endpointPass10976_10
theorem atomReplay10976 : Numerics.SpanFeatureBounds (atomOwner ⟨10976,by decide⟩) (atomSpan ⟨10976,by decide⟩) (atomLeft ⟨10976,by decide⟩) (atomRight ⟨10976,by decide⟩) := by
  have hs : atomSpan ⟨10976,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10976,by decide⟩ = (⟨3733,5400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10976,by decide⟩ = (⟨144978989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10976_0_0j0
  · exact n10976_0_0j1
  · exact n10976_0_0j2
  · exact n10976_0_0j3
  · exact n10976_0_0j4
  · exact n10976_0_0j5
  · exact n10976_0_0j6
  · exact n10976_0_0j7
  · exact n10976_0_0j8
  · exact n10976_0_0j9
  · exact n10976_0_0j10
private theorem n10977_0_0j0 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t0
private theorem n10977_0_0j1 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t1
private theorem n10977_0_0j2 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t2
private theorem n10977_0_0j3 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t3
private theorem n10977_0_0j5 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t5
private theorem n10977_0_0j6 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10977_0_0v (fun _ => activeSpan138) n10977_0_0t6
private theorem n10977_0_0j7 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t7
private theorem n10977_0_0j8 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t8
private theorem n10977_0_0j9 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10977_0_0v (by simp) n10977_0_0t9
private theorem n10977_0_0j4 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10977_valid endpointValue10978_valid endpointPass10977_4
private theorem n10977_0_0j10 : SpanFeatureComponent (atomOwner ⟨10977,by decide⟩) 138 (⟨144978989,209715200,by decide,by decide⟩ : ℚ) (⟨489316447,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10977_valid endpointValue10978_valid endpointPass10977_10
theorem atomReplay10977 : Numerics.SpanFeatureBounds (atomOwner ⟨10977,by decide⟩) (atomSpan ⟨10977,by decide⟩) (atomLeft ⟨10977,by decide⟩) (atomRight ⟨10977,by decide⟩) := by
  have hs : atomSpan ⟨10977,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10977,by decide⟩ = (⟨144978989,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10977,by decide⟩ = (⟨489316447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10977_0_0j0
  · exact n10977_0_0j1
  · exact n10977_0_0j2
  · exact n10977_0_0j3
  · exact n10977_0_0j4
  · exact n10977_0_0j5
  · exact n10977_0_0j6
  · exact n10977_0_0j7
  · exact n10977_0_0j8
  · exact n10977_0_0j9
  · exact n10977_0_0j10
private theorem n10978_0_0j0 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t0
private theorem n10978_0_0j1 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t1
private theorem n10978_0_0j2 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t2
private theorem n10978_0_0j3 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t3
private theorem n10978_0_0j5 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t5
private theorem n10978_0_0j6 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10978_0_0v (fun _ => activeSpan138) n10978_0_0t6
private theorem n10978_0_0j7 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t7
private theorem n10978_0_0j8 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t8
private theorem n10978_0_0j9 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10978_0_0v (by simp) n10978_0_0t9
private theorem n10978_0_0j4 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10978_valid endpointValue10979_valid endpointPass10978_4
private theorem n10978_0_0j10 : SpanFeatureComponent (atomOwner ⟨10978,by decide⟩) 138 (⟨489316447,707788800,by decide,by decide⟩ : ℚ) (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10978_valid endpointValue10979_valid endpointPass10978_10
theorem atomReplay10978 : Numerics.SpanFeatureBounds (atomOwner ⟨10978,by decide⟩) (atomSpan ⟨10978,by decide⟩) (atomLeft ⟨10978,by decide⟩) (atomRight ⟨10978,by decide⟩) := by
  have hs : atomSpan ⟨10978,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10978,by decide⟩ = (⟨489316447,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10978,by decide⟩ = (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10978_0_0j0
  · exact n10978_0_0j1
  · exact n10978_0_0j2
  · exact n10978_0_0j3
  · exact n10978_0_0j4
  · exact n10978_0_0j5
  · exact n10978_0_0j6
  · exact n10978_0_0j7
  · exact n10978_0_0j8
  · exact n10978_0_0j9
  · exact n10978_0_0j10
private theorem n10979_0_0j0 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t0
private theorem n10979_0_0j1 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t1
private theorem n10979_0_0j2 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t2
private theorem n10979_0_0j3 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t3
private theorem n10979_0_0j5 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t5
private theorem n10979_0_0j6 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10979_0_0v (fun _ => activeSpan138) n10979_0_0t6
private theorem n10979_0_0j7 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t7
private theorem n10979_0_0j8 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t8
private theorem n10979_0_0j9 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10979_0_0v (by simp) n10979_0_0t9
private theorem n10979_0_0j4 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10979_valid endpointValue10980_valid endpointPass10979_4
private theorem n10979_0_0j10 : SpanFeatureComponent (atomOwner ⟨10979,by decide⟩) 138 (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) (⟨2265469,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10979_valid endpointValue10980_valid endpointPass10979_10
theorem atomReplay10979 : Numerics.SpanFeatureBounds (atomOwner ⟨10979,by decide⟩) (atomSpan ⟨10979,by decide⟩) (atomLeft ⟨10979,by decide⟩) (atomRight ⟨10979,by decide⟩) := by
  have hs : atomSpan ⟨10979,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10979,by decide⟩ = (⟨3914630821,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10979,by decide⟩ = (⟨2265469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10979_0_0j0
  · exact n10979_0_0j1
  · exact n10979_0_0j2
  · exact n10979_0_0j3
  · exact n10979_0_0j4
  · exact n10979_0_0j5
  · exact n10979_0_0j6
  · exact n10979_0_0j7
  · exact n10979_0_0j8
  · exact n10979_0_0j9
  · exact n10979_0_0j10
private theorem n10980_0_0j0 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t0
private theorem n10980_0_0j1 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t1
private theorem n10980_0_0j2 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t2
private theorem n10980_0_0j3 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t3
private theorem n10980_0_0j5 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t5
private theorem n10980_0_0j6 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10980_0_0v (fun _ => activeSpan138) n10980_0_0t6
private theorem n10980_0_0j7 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t7
private theorem n10980_0_0j8 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t8
private theorem n10980_0_0j9 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10980_0_0v (by simp) n10980_0_0t9
private theorem n10980_0_0j4 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10980_valid endpointValue10981_valid endpointPass10980_4
private theorem n10980_0_0j10 : SpanFeatureComponent (atomOwner ⟨10980,by decide⟩) 138 (⟨2265469,3276800,by decide,by decide⟩ : ℚ) (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10980_valid endpointValue10981_valid endpointPass10980_10
theorem atomReplay10980 : Numerics.SpanFeatureBounds (atomOwner ⟨10980,by decide⟩) (atomSpan ⟨10980,by decide⟩) (atomLeft ⟨10980,by decide⟩) (atomRight ⟨10980,by decide⟩) := by
  have hs : atomSpan ⟨10980,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10980,by decide⟩ = (⟨2265469,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10980,by decide⟩ = (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10980_0_0j0
  · exact n10980_0_0j1
  · exact n10980_0_0j2
  · exact n10980_0_0j3
  · exact n10980_0_0j4
  · exact n10980_0_0j5
  · exact n10980_0_0j6
  · exact n10980_0_0j7
  · exact n10980_0_0j8
  · exact n10980_0_0j9
  · exact n10980_0_0j10
private theorem n10981_0_0j0 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t0
private theorem n10981_0_0j1 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t1
private theorem n10981_0_0j2 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t2
private theorem n10981_0_0j3 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t3
private theorem n10981_0_0j5 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t5
private theorem n10981_0_0j6 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10981_0_0v (fun _ => activeSpan138) n10981_0_0t6
private theorem n10981_0_0j7 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t7
private theorem n10981_0_0j8 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t8
private theorem n10981_0_0j9 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10981_0_0v (by simp) n10981_0_0t9
private theorem n10981_0_0j4 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10981_valid endpointValue10982_valid endpointPass10981_4
private theorem n10981_0_0j10 : SpanFeatureComponent (atomOwner ⟨10981,by decide⟩) 138 (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) (⟨489366341,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10981_valid endpointValue10982_valid endpointPass10981_10
theorem atomReplay10981 : Numerics.SpanFeatureBounds (atomOwner ⟨10981,by decide⟩) (atomSpan ⟨10981,by decide⟩) (atomLeft ⟨10981,by decide⟩) (atomRight ⟨10981,by decide⟩) := by
  have hs : atomSpan ⟨10981,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10981,by decide⟩ = (⟨3914830403,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10981,by decide⟩ = (⟨489366341,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10981_0_0j0
  · exact n10981_0_0j1
  · exact n10981_0_0j2
  · exact n10981_0_0j3
  · exact n10981_0_0j4
  · exact n10981_0_0j5
  · exact n10981_0_0j6
  · exact n10981_0_0j7
  · exact n10981_0_0j8
  · exact n10981_0_0j9
  · exact n10981_0_0j10
private theorem n10982_0_0j0 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t0
private theorem n10982_0_0j1 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t1
private theorem n10982_0_0j2 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t2
private theorem n10982_0_0j3 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t3
private theorem n10982_0_0j5 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t5
private theorem n10982_0_0j6 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10982_0_0v (fun _ => activeSpan138) n10982_0_0t6
private theorem n10982_0_0j7 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t7
private theorem n10982_0_0j8 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t8
private theorem n10982_0_0j9 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10982_0_0v (by simp) n10982_0_0t9
private theorem n10982_0_0j4 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10982_valid endpointValue10983_valid endpointPass10982_4
private theorem n10982_0_0j10 : SpanFeatureComponent (atomOwner ⟨10982,by decide⟩) 138 (⟨489366341,707788800,by decide,by decide⟩ : ℚ) (⟨145001163,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10982_valid endpointValue10983_valid endpointPass10982_10
theorem atomReplay10982 : Numerics.SpanFeatureBounds (atomOwner ⟨10982,by decide⟩) (atomSpan ⟨10982,by decide⟩) (atomLeft ⟨10982,by decide⟩) (atomRight ⟨10982,by decide⟩) := by
  have hs : atomSpan ⟨10982,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10982,by decide⟩ = (⟨489366341,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10982,by decide⟩ = (⟨145001163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10982_0_0j0
  · exact n10982_0_0j1
  · exact n10982_0_0j2
  · exact n10982_0_0j3
  · exact n10982_0_0j4
  · exact n10982_0_0j5
  · exact n10982_0_0j6
  · exact n10982_0_0j7
  · exact n10982_0_0j8
  · exact n10982_0_0j9
  · exact n10982_0_0j10
private theorem n10983_0_0j0 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t0
private theorem n10983_0_0j1 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t1
private theorem n10983_0_0j2 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t2
private theorem n10983_0_0j3 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t3
private theorem n10983_0_0j5 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t5
private theorem n10983_0_0j6 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10983_0_0v (fun _ => activeSpan138) n10983_0_0t6
private theorem n10983_0_0j7 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t7
private theorem n10983_0_0j8 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t8
private theorem n10983_0_0j9 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10983_0_0v (by simp) n10983_0_0t9
private theorem n10983_0_0j4 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10983_valid endpointValue10984_valid endpointPass10983_4
private theorem n10983_0_0j10 : SpanFeatureComponent (atomOwner ⟨10983,by decide⟩) 138 (⟨145001163,209715200,by decide,by decide⟩ : ℚ) (⟨7646743,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10983_valid endpointValue10984_valid endpointPass10983_10
theorem atomReplay10983 : Numerics.SpanFeatureBounds (atomOwner ⟨10983,by decide⟩) (atomSpan ⟨10983,by decide⟩) (atomLeft ⟨10983,by decide⟩) (atomRight ⟨10983,by decide⟩) := by
  have hs : atomSpan ⟨10983,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10983,by decide⟩ = (⟨145001163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10983,by decide⟩ = (⟨7646743,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10983_0_0j0
  · exact n10983_0_0j1
  · exact n10983_0_0j2
  · exact n10983_0_0j3
  · exact n10983_0_0j4
  · exact n10983_0_0j5
  · exact n10983_0_0j6
  · exact n10983_0_0j7
  · exact n10983_0_0j8
  · exact n10983_0_0j9
  · exact n10983_0_0j10
private theorem n10984_0_0j0 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t0
private theorem n10984_0_0j1 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t1
private theorem n10984_0_0j2 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t2
private theorem n10984_0_0j3 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t3
private theorem n10984_0_0j5 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t5
private theorem n10984_0_0j6 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10984_0_0v (fun _ => activeSpan138) n10984_0_0t6
private theorem n10984_0_0j7 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t7
private theorem n10984_0_0j8 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t8
private theorem n10984_0_0j9 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10984_0_0v (by simp) n10984_0_0t9
private theorem n10984_0_0j4 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10984_valid endpointValue10985_valid endpointPass10984_4
private theorem n10984_0_0j10 : SpanFeatureComponent (atomOwner ⟨10984,by decide⟩) 138 (⟨7646743,11059200,by decide,by decide⟩ : ℚ) (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10984_valid endpointValue10985_valid endpointPass10984_10
theorem atomReplay10984 : Numerics.SpanFeatureBounds (atomOwner ⟨10984,by decide⟩) (atomSpan ⟨10984,by decide⟩) (atomLeft ⟨10984,by decide⟩) (atomRight ⟨10984,by decide⟩) := by
  have hs : atomSpan ⟨10984,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10984,by decide⟩ = (⟨7646743,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10984,by decide⟩ = (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10984_0_0j0
  · exact n10984_0_0j1
  · exact n10984_0_0j2
  · exact n10984_0_0j3
  · exact n10984_0_0j4
  · exact n10984_0_0j5
  · exact n10984_0_0j6
  · exact n10984_0_0j7
  · exact n10984_0_0j8
  · exact n10984_0_0j9
  · exact n10984_0_0j10
private theorem n10985_0_0j0 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t0
private theorem n10985_0_0j1 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t1
private theorem n10985_0_0j2 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t2
private theorem n10985_0_0j3 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t3
private theorem n10985_0_0j5 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t5
private theorem n10985_0_0j6 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10985_0_0v (fun _ => activeSpan138) n10985_0_0t6
private theorem n10985_0_0j7 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t7
private theorem n10985_0_0j8 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t8
private theorem n10985_0_0j9 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10985_0_0v (by simp) n10985_0_0t9
private theorem n10985_0_0j4 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10985_valid endpointValue10986_valid endpointPass10985_4
private theorem n10985_0_0j10 : SpanFeatureComponent (atomOwner ⟨10985,by decide⟩) 138 (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) (⟨18126553,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10985_valid endpointValue10986_valid endpointPass10985_10
theorem atomReplay10985 : Numerics.SpanFeatureBounds (atomOwner ⟨10985,by decide⟩) (atomSpan ⟨10985,by decide⟩) (atomLeft ⟨10985,by decide⟩) (atomRight ⟨10985,by decide⟩) := by
  have hs : atomSpan ⟨10985,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10985,by decide⟩ = (⟨3915233767,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10985,by decide⟩ = (⟨18126553,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10985_0_0j0
  · exact n10985_0_0j1
  · exact n10985_0_0j2
  · exact n10985_0_0j3
  · exact n10985_0_0j4
  · exact n10985_0_0j5
  · exact n10985_0_0j6
  · exact n10985_0_0j7
  · exact n10985_0_0j8
  · exact n10985_0_0j9
  · exact n10985_0_0j10
private theorem n10986_0_0j0 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t0
private theorem n10986_0_0j1 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t1
private theorem n10986_0_0j2 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t2
private theorem n10986_0_0j3 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t3
private theorem n10986_0_0j5 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t5
private theorem n10986_0_0j6 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10986_0_0v (fun _ => activeSpan138) n10986_0_0t6
private theorem n10986_0_0j7 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t7
private theorem n10986_0_0j8 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t8
private theorem n10986_0_0j9 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10986_0_0v (by simp) n10986_0_0t9
private theorem n10986_0_0j4 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10986_valid endpointValue10987_valid endpointPass10986_4
private theorem n10986_0_0j10 : SpanFeatureComponent (atomOwner ⟨10986,by decide⟩) 138 (⟨18126553,26214400,by decide,by decide⟩ : ℚ) (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10986_valid endpointValue10987_valid endpointPass10986_10
theorem atomReplay10986 : Numerics.SpanFeatureBounds (atomOwner ⟨10986,by decide⟩) (atomSpan ⟨10986,by decide⟩) (atomLeft ⟨10986,by decide⟩) (atomRight ⟨10986,by decide⟩) := by
  have hs : atomSpan ⟨10986,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10986,by decide⟩ = (⟨18126553,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10986,by decide⟩ = (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10986_0_0j0
  · exact n10986_0_0j1
  · exact n10986_0_0j2
  · exact n10986_0_0j3
  · exact n10986_0_0j4
  · exact n10986_0_0j5
  · exact n10986_0_0j6
  · exact n10986_0_0j7
  · exact n10986_0_0j8
  · exact n10986_0_0j9
  · exact n10986_0_0j10
private theorem n10987_0_0j0 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t0
private theorem n10987_0_0j1 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t1
private theorem n10987_0_0j2 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t2
private theorem n10987_0_0j3 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t3
private theorem n10987_0_0j5 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t5
private theorem n10987_0_0j6 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10987_0_0v (fun _ => activeSpan138) n10987_0_0t6
private theorem n10987_0_0j7 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t7
private theorem n10987_0_0j8 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t8
private theorem n10987_0_0j9 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10987_0_0v (by simp) n10987_0_0t9
private theorem n10987_0_0j4 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10987_valid endpointValue10988_valid endpointPass10987_4
private theorem n10987_0_0j10 : SpanFeatureComponent (atomOwner ⟨10987,by decide⟩) 138 (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) (⟨61180309,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10987_valid endpointValue10988_valid endpointPass10987_10
theorem atomReplay10987 : Numerics.SpanFeatureBounds (atomOwner ⟨10987,by decide⟩) (atomSpan ⟨10987,by decide⟩) (atomLeft ⟨10987,by decide⟩) (atomRight ⟨10987,by decide⟩) := by
  have hs : atomSpan ⟨10987,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10987,by decide⟩ = (⟨3915437453,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10987,by decide⟩ = (⟨61180309,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10987_0_0j0
  · exact n10987_0_0j1
  · exact n10987_0_0j2
  · exact n10987_0_0j3
  · exact n10987_0_0j4
  · exact n10987_0_0j5
  · exact n10987_0_0j6
  · exact n10987_0_0j7
  · exact n10987_0_0j8
  · exact n10987_0_0j9
  · exact n10987_0_0j10
private theorem n10988_0_0j0 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t0
private theorem n10988_0_0j1 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t1
private theorem n10988_0_0j2 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t2
private theorem n10988_0_0j3 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t3
private theorem n10988_0_0j5 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t5
private theorem n10988_0_0j6 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10988_0_0v (fun _ => activeSpan138) n10988_0_0t6
private theorem n10988_0_0j7 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t7
private theorem n10988_0_0j8 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t8
private theorem n10988_0_0j9 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10988_0_0v (by simp) n10988_0_0t9
private theorem n10988_0_0j4 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10988_valid endpointValue10989_valid endpointPass10988_4
private theorem n10988_0_0j10 : SpanFeatureComponent (atomOwner ⟨10988,by decide⟩) 138 (⟨61180309,88473600,by decide,by decide⟩ : ℚ) (⟨145023793,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10988_valid endpointValue10989_valid endpointPass10988_10
theorem atomReplay10988 : Numerics.SpanFeatureBounds (atomOwner ⟨10988,by decide⟩) (atomSpan ⟨10988,by decide⟩) (atomLeft ⟨10988,by decide⟩) (atomRight ⟨10988,by decide⟩) := by
  have hs : atomSpan ⟨10988,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10988,by decide⟩ = (⟨61180309,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10988,by decide⟩ = (⟨145023793,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10988_0_0j0
  · exact n10988_0_0j1
  · exact n10988_0_0j2
  · exact n10988_0_0j3
  · exact n10988_0_0j4
  · exact n10988_0_0j5
  · exact n10988_0_0j6
  · exact n10988_0_0j7
  · exact n10988_0_0j8
  · exact n10988_0_0j9
  · exact n10988_0_0j10
private theorem n10989_0_0j0 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t0
private theorem n10989_0_0j1 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t1
private theorem n10989_0_0j2 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t2
private theorem n10989_0_0j3 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t3
private theorem n10989_0_0j5 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t5
private theorem n10989_0_0j6 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10989_0_0v (fun _ => activeSpan138) n10989_0_0t6
private theorem n10989_0_0j7 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t7
private theorem n10989_0_0j8 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t8
private theorem n10989_0_0j9 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10989_0_0v (by simp) n10989_0_0t9
private theorem n10989_0_0j4 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10989_valid endpointValue10990_valid endpointPass10989_4
private theorem n10989_0_0j10 : SpanFeatureComponent (atomOwner ⟨10989,by decide⟩) 138 (⟨145023793,209715200,by decide,by decide⟩ : ℚ) (⟨489468169,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10989_valid endpointValue10990_valid endpointPass10989_10
theorem atomReplay10989 : Numerics.SpanFeatureBounds (atomOwner ⟨10989,by decide⟩) (atomSpan ⟨10989,by decide⟩) (atomLeft ⟨10989,by decide⟩) (atomRight ⟨10989,by decide⟩) := by
  have hs : atomSpan ⟨10989,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10989,by decide⟩ = (⟨145023793,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10989,by decide⟩ = (⟨489468169,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10989_0_0j0
  · exact n10989_0_0j1
  · exact n10989_0_0j2
  · exact n10989_0_0j3
  · exact n10989_0_0j4
  · exact n10989_0_0j5
  · exact n10989_0_0j6
  · exact n10989_0_0j7
  · exact n10989_0_0j8
  · exact n10989_0_0j9
  · exact n10989_0_0j10
private theorem n10990_0_0j0 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t0
private theorem n10990_0_0j1 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t1
private theorem n10990_0_0j2 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t2
private theorem n10990_0_0j3 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t3
private theorem n10990_0_0j5 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t5
private theorem n10990_0_0j6 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10990_0_0v (fun _ => activeSpan138) n10990_0_0t6
private theorem n10990_0_0j7 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t7
private theorem n10990_0_0j8 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t8
private theorem n10990_0_0j9 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10990_0_0v (by simp) n10990_0_0t9
private theorem n10990_0_0j4 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10990_valid endpointValue10991_valid endpointPass10990_4
private theorem n10990_0_0j10 : SpanFeatureComponent (atomOwner ⟨10990,by decide⟩) 138 (⟨489468169,707788800,by decide,by decide⟩ : ℚ) (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10990_valid endpointValue10991_valid endpointPass10990_10
theorem atomReplay10990 : Numerics.SpanFeatureBounds (atomOwner ⟨10990,by decide⟩) (atomSpan ⟨10990,by decide⟩) (atomLeft ⟨10990,by decide⟩) (atomRight ⟨10990,by decide⟩) := by
  have hs : atomSpan ⟨10990,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10990,by decide⟩ = (⟨489468169,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10990,by decide⟩ = (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10990_0_0j0
  · exact n10990_0_0j1
  · exact n10990_0_0j2
  · exact n10990_0_0j3
  · exact n10990_0_0j4
  · exact n10990_0_0j5
  · exact n10990_0_0j6
  · exact n10990_0_0j7
  · exact n10990_0_0j8
  · exact n10990_0_0j9
  · exact n10990_0_0j10
private theorem n10991_0_0j0 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t0
private theorem n10991_0_0j1 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t1
private theorem n10991_0_0j2 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t2
private theorem n10991_0_0j3 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t3
private theorem n10991_0_0j5 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t5
private theorem n10991_0_0j6 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10991_0_0v (fun _ => activeSpan138) n10991_0_0t6
private theorem n10991_0_0j7 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t7
private theorem n10991_0_0j8 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t8
private theorem n10991_0_0j9 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10991_0_0v (by simp) n10991_0_0t9
private theorem n10991_0_0j4 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10991_valid endpointValue10992_valid endpointPass10991_4
private theorem n10991_0_0j10 : SpanFeatureComponent (atomOwner ⟨10991,by decide⟩) 138 (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) (⟨35409,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10991_valid endpointValue10992_valid endpointPass10991_10
theorem atomReplay10991 : Numerics.SpanFeatureBounds (atomOwner ⟨10991,by decide⟩) (atomSpan ⟨10991,by decide⟩) (atomLeft ⟨10991,by decide⟩) (atomRight ⟨10991,by decide⟩) := by
  have hs : atomSpan ⟨10991,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10991,by decide⟩ = (⟨3915848593,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10991,by decide⟩ = (⟨35409,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10991_0_0j0
  · exact n10991_0_0j1
  · exact n10991_0_0j2
  · exact n10991_0_0j3
  · exact n10991_0_0j4
  · exact n10991_0_0j5
  · exact n10991_0_0j6
  · exact n10991_0_0j7
  · exact n10991_0_0j8
  · exact n10991_0_0j9
  · exact n10991_0_0j10
private theorem n10992_0_0j0 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t0
private theorem n10992_0_0j1 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t1
private theorem n10992_0_0j2 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t2
private theorem n10992_0_0j3 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t3
private theorem n10992_0_0j5 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t5
private theorem n10992_0_0j6 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10992_0_0v (fun _ => activeSpan138) n10992_0_0t6
private theorem n10992_0_0j7 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t7
private theorem n10992_0_0j8 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t8
private theorem n10992_0_0j9 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10992_0_0v (by simp) n10992_0_0t9
private theorem n10992_0_0j4 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10992_valid endpointValue10993_valid endpointPass10992_4
private theorem n10992_0_0j10 : SpanFeatureComponent (atomOwner ⟨10992,by decide⟩) 138 (⟨35409,51200,by decide,by decide⟩ : ℚ) (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10992_valid endpointValue10993_valid endpointPass10992_10
theorem atomReplay10992 : Numerics.SpanFeatureBounds (atomOwner ⟨10992,by decide⟩) (atomSpan ⟨10992,by decide⟩) (atomLeft ⟨10992,by decide⟩) (atomRight ⟨10992,by decide⟩) := by
  have hs : atomSpan ⟨10992,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10992,by decide⟩ = (⟨35409,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10992,by decide⟩ = (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10992_0_0j0
  · exact n10992_0_0j1
  · exact n10992_0_0j2
  · exact n10992_0_0j3
  · exact n10992_0_0j4
  · exact n10992_0_0j5
  · exact n10992_0_0j6
  · exact n10992_0_0j7
  · exact n10992_0_0j8
  · exact n10992_0_0j9
  · exact n10992_0_0j10
private theorem n10993_0_0j0 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t0
private theorem n10993_0_0j1 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t1
private theorem n10993_0_0j2 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t2
private theorem n10993_0_0j3 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t3
private theorem n10993_0_0j5 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t5
private theorem n10993_0_0j6 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10993_0_0v (fun _ => activeSpan138) n10993_0_0t6
private theorem n10993_0_0j7 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t7
private theorem n10993_0_0j8 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t8
private theorem n10993_0_0j9 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10993_0_0v (by simp) n10993_0_0t9
private theorem n10993_0_0j4 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10993_valid endpointValue10994_valid endpointPass10993_4
private theorem n10993_0_0j10 : SpanFeatureComponent (atomOwner ⟨10993,by decide⟩) 138 (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) (⟨489520007,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10993_valid endpointValue10994_valid endpointPass10993_10
theorem atomReplay10993 : Numerics.SpanFeatureBounds (atomOwner ⟨10993,by decide⟩) (atomSpan ⟨10993,by decide⟩) (atomLeft ⟨10993,by decide⟩) (atomRight ⟨10993,by decide⟩) := by
  have hs : atomSpan ⟨10993,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10993,by decide⟩ = (⟨3916055951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10993,by decide⟩ = (⟨489520007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10993_0_0j0
  · exact n10993_0_0j1
  · exact n10993_0_0j2
  · exact n10993_0_0j3
  · exact n10993_0_0j4
  · exact n10993_0_0j5
  · exact n10993_0_0j6
  · exact n10993_0_0j7
  · exact n10993_0_0j8
  · exact n10993_0_0j9
  · exact n10993_0_0j10
private theorem n10994_0_0j0 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t0
private theorem n10994_0_0j1 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t1
private theorem n10994_0_0j2 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t2
private theorem n10994_0_0j3 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t3
private theorem n10994_0_0j5 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t5
private theorem n10994_0_0j6 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10994_0_0v (fun _ => activeSpan138) n10994_0_0t6
private theorem n10994_0_0j7 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t7
private theorem n10994_0_0j8 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t8
private theorem n10994_0_0j9 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10994_0_0v (by simp) n10994_0_0t9
private theorem n10994_0_0j4 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10994_valid endpointValue10995_valid endpointPass10994_4
private theorem n10994_0_0j10 : SpanFeatureComponent (atomOwner ⟨10994,by decide⟩) 138 (⟨489520007,707788800,by decide,by decide⟩ : ℚ) (⟨145046831,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10994_valid endpointValue10995_valid endpointPass10994_10
theorem atomReplay10994 : Numerics.SpanFeatureBounds (atomOwner ⟨10994,by decide⟩) (atomSpan ⟨10994,by decide⟩) (atomLeft ⟨10994,by decide⟩) (atomRight ⟨10994,by decide⟩) := by
  have hs : atomSpan ⟨10994,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10994,by decide⟩ = (⟨489520007,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10994,by decide⟩ = (⟨145046831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10994_0_0j0
  · exact n10994_0_0j1
  · exact n10994_0_0j2
  · exact n10994_0_0j3
  · exact n10994_0_0j4
  · exact n10994_0_0j5
  · exact n10994_0_0j6
  · exact n10994_0_0j7
  · exact n10994_0_0j8
  · exact n10994_0_0j9
  · exact n10994_0_0j10
private theorem n10995_0_0j0 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t0
private theorem n10995_0_0j1 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t1
private theorem n10995_0_0j2 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t2
private theorem n10995_0_0j3 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t3
private theorem n10995_0_0j5 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t5
private theorem n10995_0_0j6 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10995_0_0v (fun _ => activeSpan138) n10995_0_0t6
private theorem n10995_0_0j7 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t7
private theorem n10995_0_0j8 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t8
private theorem n10995_0_0j9 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10995_0_0v (by simp) n10995_0_0t9
private theorem n10995_0_0j4 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10995_valid endpointValue10996_valid endpointPass10995_4
private theorem n10995_0_0j10 : SpanFeatureComponent (atomOwner ⟨10995,by decide⟩) 138 (⟨145046831,209715200,by decide,by decide⟩ : ℚ) (⟨61193267,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10995_valid endpointValue10996_valid endpointPass10995_10
theorem atomReplay10995 : Numerics.SpanFeatureBounds (atomOwner ⟨10995,by decide⟩) (atomSpan ⟨10995,by decide⟩) (atomLeft ⟨10995,by decide⟩) (atomRight ⟨10995,by decide⟩) := by
  have hs : atomSpan ⟨10995,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10995,by decide⟩ = (⟨145046831,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10995,by decide⟩ = (⟨61193267,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10995_0_0j0
  · exact n10995_0_0j1
  · exact n10995_0_0j2
  · exact n10995_0_0j3
  · exact n10995_0_0j4
  · exact n10995_0_0j5
  · exact n10995_0_0j6
  · exact n10995_0_0j7
  · exact n10995_0_0j8
  · exact n10995_0_0j9
  · exact n10995_0_0j10
private theorem n10996_0_0j0 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t0
private theorem n10996_0_0j1 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t1
private theorem n10996_0_0j2 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t2
private theorem n10996_0_0j3 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t3
private theorem n10996_0_0j5 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t5
private theorem n10996_0_0j6 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10996_0_0v (fun _ => activeSpan138) n10996_0_0t6
private theorem n10996_0_0j7 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t7
private theorem n10996_0_0j8 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t8
private theorem n10996_0_0j9 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10996_0_0v (by simp) n10996_0_0t9
private theorem n10996_0_0j4 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10996_valid endpointValue10997_valid endpointPass10996_4
private theorem n10996_0_0j10 : SpanFeatureComponent (atomOwner ⟨10996,by decide⟩) 138 (⟨61193267,88473600,by decide,by decide⟩ : ℚ) (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10996_valid endpointValue10997_valid endpointPass10996_10
theorem atomReplay10996 : Numerics.SpanFeatureBounds (atomOwner ⟨10996,by decide⟩) (atomSpan ⟨10996,by decide⟩) (atomLeft ⟨10996,by decide⟩) (atomRight ⟨10996,by decide⟩) := by
  have hs : atomSpan ⟨10996,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10996,by decide⟩ = (⟨61193267,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10996,by decide⟩ = (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10996_0_0j0
  · exact n10996_0_0j1
  · exact n10996_0_0j2
  · exact n10996_0_0j3
  · exact n10996_0_0j4
  · exact n10996_0_0j5
  · exact n10996_0_0j6
  · exact n10996_0_0j7
  · exact n10996_0_0j8
  · exact n10996_0_0j9
  · exact n10996_0_0j10
private theorem n10997_0_0j0 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t0
private theorem n10997_0_0j1 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t1
private theorem n10997_0_0j2 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t2
private theorem n10997_0_0j3 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t3
private theorem n10997_0_0j5 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t5
private theorem n10997_0_0j6 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10997_0_0v (fun _ => activeSpan138) n10997_0_0t6
private theorem n10997_0_0j7 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t7
private theorem n10997_0_0j8 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t8
private theorem n10997_0_0j9 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10997_0_0v (by simp) n10997_0_0t9
private theorem n10997_0_0j4 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10997_valid endpointValue10998_valid endpointPass10997_4
private theorem n10997_0_0j10 : SpanFeatureComponent (atomOwner ⟨10997,by decide⟩) 138 (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) (⟨18132311,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10997_valid endpointValue10998_valid endpointPass10997_10
theorem atomReplay10997 : Numerics.SpanFeatureBounds (atomOwner ⟨10997,by decide⟩) (atomSpan ⟨10997,by decide⟩) (atomLeft ⟨10997,by decide⟩) (atomRight ⟨10997,by decide⟩) := by
  have hs : atomSpan ⟨10997,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10997,by decide⟩ = (⟨3916474003,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10997,by decide⟩ = (⟨18132311,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10997_0_0j0
  · exact n10997_0_0j1
  · exact n10997_0_0j2
  · exact n10997_0_0j3
  · exact n10997_0_0j4
  · exact n10997_0_0j5
  · exact n10997_0_0j6
  · exact n10997_0_0j7
  · exact n10997_0_0j8
  · exact n10997_0_0j9
  · exact n10997_0_0j10
private theorem n10998_0_0j0 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t0
private theorem n10998_0_0j1 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t1
private theorem n10998_0_0j2 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t2
private theorem n10998_0_0j3 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t3
private theorem n10998_0_0j5 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t5
private theorem n10998_0_0j6 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10998_0_0v (fun _ => activeSpan138) n10998_0_0t6
private theorem n10998_0_0j7 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t7
private theorem n10998_0_0j8 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t8
private theorem n10998_0_0j9 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10998_0_0v (by simp) n10998_0_0t9
private theorem n10998_0_0j4 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10998_valid endpointValue10999_valid endpointPass10998_4
private theorem n10998_0_0j10 : SpanFeatureComponent (atomOwner ⟨10998,by decide⟩) 138 (⟨18132311,26214400,by decide,by decide⟩ : ℚ) (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10998_valid endpointValue10999_valid endpointPass10998_10
theorem atomReplay10998 : Numerics.SpanFeatureBounds (atomOwner ⟨10998,by decide⟩) (atomSpan ⟨10998,by decide⟩) (atomLeft ⟨10998,by decide⟩) (atomRight ⟨10998,by decide⟩) := by
  have hs : atomSpan ⟨10998,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10998,by decide⟩ = (⟨18132311,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10998,by decide⟩ = (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10998_0_0j0
  · exact n10998_0_0j1
  · exact n10998_0_0j2
  · exact n10998_0_0j3
  · exact n10998_0_0j4
  · exact n10998_0_0j5
  · exact n10998_0_0j6
  · exact n10998_0_0j7
  · exact n10998_0_0j8
  · exact n10998_0_0j9
  · exact n10998_0_0j10
private theorem n10999_0_0j0 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t0
private theorem n10999_0_0j1 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t1
private theorem n10999_0_0j2 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t2
private theorem n10999_0_0j3 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t3
private theorem n10999_0_0j5 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t5
private theorem n10999_0_0j6 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10999_0_0v (fun _ => activeSpan138) n10999_0_0t6
private theorem n10999_0_0j7 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t7
private theorem n10999_0_0j8 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t8
private theorem n10999_0_0j9 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10999_0_0v (by simp) n10999_0_0t9
private theorem n10999_0_0j4 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10999_valid endpointValue11000_valid endpointPass10999_4
private theorem n10999_0_0j10 : SpanFeatureComponent (atomOwner ⟨10999,by decide⟩) 138 (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) (⟨7649981,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10999_valid endpointValue11000_valid endpointPass10999_10
theorem atomReplay10999 : Numerics.SpanFeatureBounds (atomOwner ⟨10999,by decide⟩) (atomSpan ⟨10999,by decide⟩) (atomLeft ⟨10999,by decide⟩) (atomRight ⟨10999,by decide⟩) := by
  have hs : atomSpan ⟨10999,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10999,by decide⟩ = (⟨3916684601,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10999,by decide⟩ = (⟨7649981,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10999_0_0j0
  · exact n10999_0_0j1
  · exact n10999_0_0j2
  · exact n10999_0_0j3
  · exact n10999_0_0j4
  · exact n10999_0_0j5
  · exact n10999_0_0j6
  · exact n10999_0_0j7
  · exact n10999_0_0j8
  · exact n10999_0_0j9
  · exact n10999_0_0j10
private theorem n11000_0_0j0 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t0
private theorem n11000_0_0j1 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t1
private theorem n11000_0_0j2 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t2
private theorem n11000_0_0j3 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t3
private theorem n11000_0_0j5 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t5
private theorem n11000_0_0j6 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11000_0_0v (fun _ => activeSpan138) n11000_0_0t6
private theorem n11000_0_0j7 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t7
private theorem n11000_0_0j8 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t8
private theorem n11000_0_0j9 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11000_0_0v (by simp) n11000_0_0t9
private theorem n11000_0_0j4 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11000_valid endpointValue11001_valid endpointPass11000_4
private theorem n11000_0_0j10 : SpanFeatureComponent (atomOwner ⟨11000,by decide⟩) 138 (⟨7649981,11059200,by decide,by decide⟩ : ℚ) (⟨145070229,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11000_valid endpointValue11001_valid endpointPass11000_10
theorem atomReplay11000 : Numerics.SpanFeatureBounds (atomOwner ⟨11000,by decide⟩) (atomSpan ⟨11000,by decide⟩) (atomLeft ⟨11000,by decide⟩) (atomRight ⟨11000,by decide⟩) := by
  have hs : atomSpan ⟨11000,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11000,by decide⟩ = (⟨7649981,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11000,by decide⟩ = (⟨145070229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11000_0_0j0
  · exact n11000_0_0j1
  · exact n11000_0_0j2
  · exact n11000_0_0j3
  · exact n11000_0_0j4
  · exact n11000_0_0j5
  · exact n11000_0_0j6
  · exact n11000_0_0j7
  · exact n11000_0_0j8
  · exact n11000_0_0j9
  · exact n11000_0_0j10
private theorem n11001_0_0j0 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t0
private theorem n11001_0_0j1 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t1
private theorem n11001_0_0j2 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t2
private theorem n11001_0_0j3 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t3
private theorem n11001_0_0j5 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t5
private theorem n11001_0_0j6 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11001_0_0v (fun _ => activeSpan138) n11001_0_0t6
private theorem n11001_0_0j7 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t7
private theorem n11001_0_0j8 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t8
private theorem n11001_0_0j9 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11001_0_0v (by simp) n11001_0_0t9
private theorem n11001_0_0j4 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11001_valid endpointValue11002_valid endpointPass11001_4
private theorem n11001_0_0j10 : SpanFeatureComponent (atomOwner ⟨11001,by decide⟩) 138 (⟨145070229,209715200,by decide,by decide⟩ : ℚ) (⟨489625291,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11001_valid endpointValue11002_valid endpointPass11001_10
theorem atomReplay11001 : Numerics.SpanFeatureBounds (atomOwner ⟨11001,by decide⟩) (atomSpan ⟨11001,by decide⟩) (atomLeft ⟨11001,by decide⟩) (atomRight ⟨11001,by decide⟩) := by
  have hs : atomSpan ⟨11001,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11001,by decide⟩ = (⟨145070229,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11001,by decide⟩ = (⟨489625291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11001_0_0j0
  · exact n11001_0_0j1
  · exact n11001_0_0j2
  · exact n11001_0_0j3
  · exact n11001_0_0j4
  · exact n11001_0_0j5
  · exact n11001_0_0j6
  · exact n11001_0_0j7
  · exact n11001_0_0j8
  · exact n11001_0_0j9
  · exact n11001_0_0j10
private theorem n11002_0_0j0 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t0
private theorem n11002_0_0j1 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t1
private theorem n11002_0_0j2 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t2
private theorem n11002_0_0j3 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t3
private theorem n11002_0_0j5 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t5
private theorem n11002_0_0j6 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11002_0_0v (fun _ => activeSpan138) n11002_0_0t6
private theorem n11002_0_0j7 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t7
private theorem n11002_0_0j8 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t8
private theorem n11002_0_0j9 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11002_0_0v (by simp) n11002_0_0t9
private theorem n11002_0_0j4 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11002_valid endpointValue11003_valid endpointPass11002_4
private theorem n11002_0_0j10 : SpanFeatureComponent (atomOwner ⟨11002,by decide⟩) 138 (⟨489625291,707788800,by decide,by decide⟩ : ℚ) (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11002_valid endpointValue11003_valid endpointPass11002_10
theorem atomReplay11002 : Numerics.SpanFeatureBounds (atomOwner ⟨11002,by decide⟩) (atomSpan ⟨11002,by decide⟩) (atomLeft ⟨11002,by decide⟩) (atomRight ⟨11002,by decide⟩) := by
  have hs : atomSpan ⟨11002,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11002,by decide⟩ = (⟨489625291,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11002,by decide⟩ = (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11002_0_0j0
  · exact n11002_0_0j1
  · exact n11002_0_0j2
  · exact n11002_0_0j3
  · exact n11002_0_0j4
  · exact n11002_0_0j5
  · exact n11002_0_0j6
  · exact n11002_0_0j7
  · exact n11002_0_0j8
  · exact n11002_0_0j9
  · exact n11002_0_0j10
private theorem n11003_0_0j0 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t0
private theorem n11003_0_0j1 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t1
private theorem n11003_0_0j2 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t2
private theorem n11003_0_0j3 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t3
private theorem n11003_0_0j5 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t5
private theorem n11003_0_0j6 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11003_0_0v (fun _ => activeSpan138) n11003_0_0t6
private theorem n11003_0_0j7 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t7
private theorem n11003_0_0j8 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t8
private theorem n11003_0_0j9 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11003_0_0v (by simp) n11003_0_0t9
private theorem n11003_0_0j4 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11003_valid endpointValue11004_valid endpointPass11003_4
private theorem n11003_0_0j10 : SpanFeatureComponent (atomOwner ⟨11003,by decide⟩) 138 (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) (⟨2266907,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11003_valid endpointValue11004_valid endpointPass11003_10
theorem atomReplay11003 : Numerics.SpanFeatureBounds (atomOwner ⟨11003,by decide⟩) (atomSpan ⟨11003,by decide⟩) (atomLeft ⟨11003,by decide⟩) (atomRight ⟨11003,by decide⟩) := by
  have hs : atomSpan ⟨11003,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11003,by decide⟩ = (⟨3917108701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11003,by decide⟩ = (⟨2266907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11003_0_0j0
  · exact n11003_0_0j1
  · exact n11003_0_0j2
  · exact n11003_0_0j3
  · exact n11003_0_0j4
  · exact n11003_0_0j5
  · exact n11003_0_0j6
  · exact n11003_0_0j7
  · exact n11003_0_0j8
  · exact n11003_0_0j9
  · exact n11003_0_0j10
private theorem n11004_0_0j0 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t0
private theorem n11004_0_0j1 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t1
private theorem n11004_0_0j2 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t2
private theorem n11004_0_0j3 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t3
private theorem n11004_0_0j5 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t5
private theorem n11004_0_0j6 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11004_0_0v (fun _ => activeSpan138) n11004_0_0t6
private theorem n11004_0_0j7 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t7
private theorem n11004_0_0j8 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t8
private theorem n11004_0_0j9 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11004_0_0v (by simp) n11004_0_0t9
private theorem n11004_0_0j4 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11004_valid endpointValue11005_valid endpointPass11004_4
private theorem n11004_0_0j10 : SpanFeatureComponent (atomOwner ⟨11004,by decide⟩) 138 (⟨2266907,3276800,by decide,by decide⟩ : ℚ) (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11004_valid endpointValue11005_valid endpointPass11004_10
theorem atomReplay11004 : Numerics.SpanFeatureBounds (atomOwner ⟨11004,by decide⟩) (atomSpan ⟨11004,by decide⟩) (atomLeft ⟨11004,by decide⟩) (atomRight ⟨11004,by decide⟩) := by
  have hs : atomSpan ⟨11004,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11004,by decide⟩ = (⟨2266907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11004,by decide⟩ = (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11004_0_0j0
  · exact n11004_0_0j1
  · exact n11004_0_0j2
  · exact n11004_0_0j3
  · exact n11004_0_0j4
  · exact n11004_0_0j5
  · exact n11004_0_0j6
  · exact n11004_0_0j7
  · exact n11004_0_0j8
  · exact n11004_0_0j9
  · exact n11004_0_0j10
private theorem n11005_0_0j0 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t0
private theorem n11005_0_0j1 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t1
private theorem n11005_0_0j2 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t2
private theorem n11005_0_0j3 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t3
private theorem n11005_0_0j5 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t5
private theorem n11005_0_0j6 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11005_0_0v (fun _ => activeSpan138) n11005_0_0t6
private theorem n11005_0_0j7 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t7
private theorem n11005_0_0j8 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t8
private theorem n11005_0_0j9 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11005_0_0v (by simp) n11005_0_0t9
private theorem n11005_0_0j4 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11005_valid endpointValue11006_valid endpointPass11005_4
private theorem n11005_0_0j10 : SpanFeatureComponent (atomOwner ⟨11005,by decide⟩) 138 (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) (⟨489678641,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11005_valid endpointValue11006_valid endpointPass11005_10
theorem atomReplay11005 : Numerics.SpanFeatureBounds (atomOwner ⟨11005,by decide⟩) (atomSpan ⟨11005,by decide⟩) (atomLeft ⟨11005,by decide⟩) (atomRight ⟨11005,by decide⟩) := by
  have hs : atomSpan ⟨11005,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11005,by decide⟩ = (⟨3917322107,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11005,by decide⟩ = (⟨489678641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11005_0_0j0
  · exact n11005_0_0j1
  · exact n11005_0_0j2
  · exact n11005_0_0j3
  · exact n11005_0_0j4
  · exact n11005_0_0j5
  · exact n11005_0_0j6
  · exact n11005_0_0j7
  · exact n11005_0_0j8
  · exact n11005_0_0j9
  · exact n11005_0_0j10
private theorem n11006_0_0j0 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t0
private theorem n11006_0_0j1 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t1
private theorem n11006_0_0j2 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t2
private theorem n11006_0_0j3 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t3
private theorem n11006_0_0j5 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t5
private theorem n11006_0_0j6 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11006_0_0v (fun _ => activeSpan138) n11006_0_0t6
private theorem n11006_0_0j7 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t7
private theorem n11006_0_0j8 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t8
private theorem n11006_0_0j9 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11006_0_0v (by simp) n11006_0_0t9
private theorem n11006_0_0j4 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11006_valid endpointValue11007_valid endpointPass11006_4
private theorem n11006_0_0j10 : SpanFeatureComponent (atomOwner ⟨11006,by decide⟩) 138 (⟨489678641,707788800,by decide,by decide⟩ : ℚ) (⟨145093939,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11006_valid endpointValue11007_valid endpointPass11006_10
theorem atomReplay11006 : Numerics.SpanFeatureBounds (atomOwner ⟨11006,by decide⟩) (atomSpan ⟨11006,by decide⟩) (atomLeft ⟨11006,by decide⟩) (atomRight ⟨11006,by decide⟩) := by
  have hs : atomSpan ⟨11006,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11006,by decide⟩ = (⟨489678641,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11006,by decide⟩ = (⟨145093939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11006_0_0j0
  · exact n11006_0_0j1
  · exact n11006_0_0j2
  · exact n11006_0_0j3
  · exact n11006_0_0j4
  · exact n11006_0_0j5
  · exact n11006_0_0j6
  · exact n11006_0_0j7
  · exact n11006_0_0j8
  · exact n11006_0_0j9
  · exact n11006_0_0j10
private theorem n11007_0_0j0 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t0
private theorem n11007_0_0j1 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t1
private theorem n11007_0_0j2 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t2
private theorem n11007_0_0j3 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t3
private theorem n11007_0_0j5 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t5
private theorem n11007_0_0j6 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n11007_0_0v (fun _ => activeSpan138) n11007_0_0t6
private theorem n11007_0_0j7 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t7
private theorem n11007_0_0j8 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t8
private theorem n11007_0_0j9 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11007_0_0v (by simp) n11007_0_0t9
private theorem n11007_0_0j4 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion152.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11007_valid endpointValue11008_valid endpointPass11007_4
private theorem n11007_0_0j10 : SpanFeatureComponent (atomOwner ⟨11007,by decide⟩) 138 (⟨145093939,209715200,by decide,by decide⟩ : ℚ) (⟨119557,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion400.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue11007_valid endpointValue11008_valid endpointPass11007_10
theorem atomReplay11007 : Numerics.SpanFeatureBounds (atomOwner ⟨11007,by decide⟩) (atomSpan ⟨11007,by decide⟩) (atomLeft ⟨11007,by decide⟩) (atomRight ⟨11007,by decide⟩) := by
  have hs : atomSpan ⟨11007,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨11007,by decide⟩ = (⟨145093939,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11007,by decide⟩ = (⟨119557,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11007_0_0j0
  · exact n11007_0_0j1
  · exact n11007_0_0j2
  · exact n11007_0_0j3
  · exact n11007_0_0j4
  · exact n11007_0_0j5
  · exact n11007_0_0j6
  · exact n11007_0_0j7
  · exact n11007_0_0j8
  · exact n11007_0_0j9
  · exact n11007_0_0j10

theorem replayPart343 : CoversIndices AtomReplayed 10976 11008 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10976 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10976
  · intro h
    exact atomReplay10977
  · intro h
    exact atomReplay10978
  · intro h
    exact atomReplay10979
  · intro h
    exact atomReplay10980
  · intro h
    exact atomReplay10981
  · intro h
    exact atomReplay10982
  · intro h
    exact atomReplay10983
  · intro h
    exact atomReplay10984
  · intro h
    exact atomReplay10985
  · intro h
    exact atomReplay10986
  · intro h
    exact atomReplay10987
  · intro h
    exact atomReplay10988
  · intro h
    exact atomReplay10989
  · intro h
    exact atomReplay10990
  · intro h
    exact atomReplay10991
  · intro h
    exact atomReplay10992
  · intro h
    exact atomReplay10993
  · intro h
    exact atomReplay10994
  · intro h
    exact atomReplay10995
  · intro h
    exact atomReplay10996
  · intro h
    exact atomReplay10997
  · intro h
    exact atomReplay10998
  · intro h
    exact atomReplay10999
  · intro h
    exact atomReplay11000
  · intro h
    exact atomReplay11001
  · intro h
    exact atomReplay11002
  · intro h
    exact atomReplay11003
  · intro h
    exact atomReplay11004
  · intro h
    exact atomReplay11005
  · intro h
    exact atomReplay11006
  · intro h
    exact atomReplay11007
end Frankl.CertificateFeature
