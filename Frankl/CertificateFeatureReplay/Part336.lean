import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part336
import Frankl.CertificateFeatureReplay.Part334
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10752_0_0j0 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t0
private theorem n10752_0_0j1 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t1
private theorem n10752_0_0j2 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t2
private theorem n10752_0_0j3 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t3
private theorem n10752_0_0j5 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t5
private theorem n10752_0_0j6 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10752_0_0v (fun _ => activeSpan137) n10752_0_0t6
private theorem n10752_0_0j7 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t7
private theorem n10752_0_0j8 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t8
private theorem n10752_0_0j9 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10752_0_0v (by simp) n10752_0_0t9
private theorem n10752_0_0j4 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10752_valid endpointValue10753_valid endpointPass10752_4
private theorem n10752_0_0j10 : SpanFeatureComponent (atomOwner ⟨10752,by decide⟩) 137 (⟨487714157,707788800,by decide,by decide⟩ : ℚ) (⟨144511163,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10752_valid endpointValue10753_valid endpointPass10752_10
theorem atomReplay10752 : Numerics.SpanFeatureBounds (atomOwner ⟨10752,by decide⟩) (atomSpan ⟨10752,by decide⟩) (atomLeft ⟨10752,by decide⟩) (atomRight ⟨10752,by decide⟩) := by
  have hs : atomSpan ⟨10752,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10752,by decide⟩ = (⟨487714157,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10752,by decide⟩ = (⟨144511163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10752_0_0j0
  · exact n10752_0_0j1
  · exact n10752_0_0j2
  · exact n10752_0_0j3
  · exact n10752_0_0j4
  · exact n10752_0_0j5
  · exact n10752_0_0j6
  · exact n10752_0_0j7
  · exact n10752_0_0j8
  · exact n10752_0_0j9
  · exact n10752_0_0j10
private theorem n10753_0_0j0 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t0
private theorem n10753_0_0j1 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t1
private theorem n10753_0_0j2 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t2
private theorem n10753_0_0j3 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t3
private theorem n10753_0_0j5 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t5
private theorem n10753_0_0j6 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10753_0_0v (fun _ => activeSpan137) n10753_0_0t6
private theorem n10753_0_0j7 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t7
private theorem n10753_0_0j8 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t8
private theorem n10753_0_0j9 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10753_0_0v (by simp) n10753_0_0t9
private theorem n10753_0_0j4 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10753_valid endpointValue10754_valid endpointPass10753_4
private theorem n10753_0_0j10 : SpanFeatureComponent (atomOwner ⟨10753,by decide⟩) 137 (⟨144511163,209715200,by decide,by decide⟩ : ℚ) (⟨7620877,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10753_valid endpointValue10754_valid endpointPass10753_10
theorem atomReplay10753 : Numerics.SpanFeatureBounds (atomOwner ⟨10753,by decide⟩) (atomSpan ⟨10753,by decide⟩) (atomLeft ⟨10753,by decide⟩) (atomRight ⟨10753,by decide⟩) := by
  have hs : atomSpan ⟨10753,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10753,by decide⟩ = (⟨144511163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10753,by decide⟩ = (⟨7620877,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10753_0_0j0
  · exact n10753_0_0j1
  · exact n10753_0_0j2
  · exact n10753_0_0j3
  · exact n10753_0_0j4
  · exact n10753_0_0j5
  · exact n10753_0_0j6
  · exact n10753_0_0j7
  · exact n10753_0_0j8
  · exact n10753_0_0j9
  · exact n10753_0_0j10
private theorem n10754_0_0j0 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t0
private theorem n10754_0_0j1 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t1
private theorem n10754_0_0j2 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t2
private theorem n10754_0_0j3 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t3
private theorem n10754_0_0j5 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t5
private theorem n10754_0_0j6 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10754_0_0v (fun _ => activeSpan137) n10754_0_0t6
private theorem n10754_0_0j7 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t7
private theorem n10754_0_0j8 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t8
private theorem n10754_0_0j9 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10754_0_0v (by simp) n10754_0_0t9
private theorem n10754_0_0j4 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10754_valid endpointValue10755_valid endpointPass10754_4
private theorem n10754_0_0j10 : SpanFeatureComponent (atomOwner ⟨10754,by decide⟩) 137 (⟨7620877,11059200,by decide,by decide⟩ : ℚ) (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10754_valid endpointValue10755_valid endpointPass10754_10
theorem atomReplay10754 : Numerics.SpanFeatureBounds (atomOwner ⟨10754,by decide⟩) (atomSpan ⟨10754,by decide⟩) (atomLeft ⟨10754,by decide⟩) (atomRight ⟨10754,by decide⟩) := by
  have hs : atomSpan ⟨10754,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10754,by decide⟩ = (⟨7620877,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10754,by decide⟩ = (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10754_0_0j0
  · exact n10754_0_0j1
  · exact n10754_0_0j2
  · exact n10754_0_0j3
  · exact n10754_0_0j4
  · exact n10754_0_0j5
  · exact n10754_0_0j6
  · exact n10754_0_0j7
  · exact n10754_0_0j8
  · exact n10754_0_0j9
  · exact n10754_0_0j10
private theorem n10755_0_0j0 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t0
private theorem n10755_0_0j1 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t1
private theorem n10755_0_0j2 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t2
private theorem n10755_0_0j3 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t3
private theorem n10755_0_0j5 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t5
private theorem n10755_0_0j6 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10755_0_0v (fun _ => activeSpan137) n10755_0_0t6
private theorem n10755_0_0j7 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t7
private theorem n10755_0_0j8 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t8
private theorem n10755_0_0j9 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10755_0_0v (by simp) n10755_0_0t9
private theorem n10755_0_0j4 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10755_valid endpointValue10756_valid endpointPass10755_4
private theorem n10755_0_0j10 : SpanFeatureComponent (atomOwner ⟨10755,by decide⟩) 137 (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) (⟨3613021,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10755_valid endpointValue10756_valid endpointPass10755_10
theorem atomReplay10755 : Numerics.SpanFeatureBounds (atomOwner ⟨10755,by decide⟩) (atomSpan ⟨10755,by decide⟩) (atomLeft ⟨10755,by decide⟩) (atomRight ⟨10755,by decide⟩) := by
  have hs : atomSpan ⟨10755,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10755,by decide⟩ = (⟨3901976119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10755,by decide⟩ = (⟨3613021,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10755_0_0j0
  · exact n10755_0_0j1
  · exact n10755_0_0j2
  · exact n10755_0_0j3
  · exact n10755_0_0j4
  · exact n10755_0_0j5
  · exact n10755_0_0j6
  · exact n10755_0_0j7
  · exact n10755_0_0j8
  · exact n10755_0_0j9
  · exact n10755_0_0j10
private theorem n10756_0_0j0 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t0
private theorem n10756_0_0j1 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t1
private theorem n10756_0_0j2 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t2
private theorem n10756_0_0j3 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t3
private theorem n10756_0_0j5 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t5
private theorem n10756_0_0j6 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10756_0_0v (fun _ => activeSpan137) n10756_0_0t6
private theorem n10756_0_0j7 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t7
private theorem n10756_0_0j8 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t8
private theorem n10756_0_0j9 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10756_0_0v (by simp) n10756_0_0t9
private theorem n10756_0_0j4 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10756_valid endpointValue10757_valid endpointPass10756_4
private theorem n10756_0_0j10 : SpanFeatureComponent (atomOwner ⟨10756,by decide⟩) 137 (⟨3613021,5242880,by decide,by decide⟩ : ℚ) (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10756_valid endpointValue10757_valid endpointPass10756_10
theorem atomReplay10756 : Numerics.SpanFeatureBounds (atomOwner ⟨10756,by decide⟩) (atomSpan ⟨10756,by decide⟩) (atomLeft ⟨10756,by decide⟩) (atomRight ⟨10756,by decide⟩) := by
  have hs : atomSpan ⟨10756,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10756,by decide⟩ = (⟨3613021,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10756,by decide⟩ = (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10756_0_0j0
  · exact n10756_0_0j1
  · exact n10756_0_0j2
  · exact n10756_0_0j3
  · exact n10756_0_0j4
  · exact n10756_0_0j5
  · exact n10756_0_0j6
  · exact n10756_0_0j7
  · exact n10756_0_0j8
  · exact n10756_0_0j9
  · exact n10756_0_0j10
private theorem n10757_0_0j0 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t0
private theorem n10757_0_0j1 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t1
private theorem n10757_0_0j2 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t2
private theorem n10757_0_0j3 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t3
private theorem n10757_0_0j5 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t5
private theorem n10757_0_0j6 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10757_0_0v (fun _ => activeSpan137) n10757_0_0t6
private theorem n10757_0_0j7 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t7
private theorem n10757_0_0j8 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t8
private theorem n10757_0_0j9 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10757_0_0v (by simp) n10757_0_0t9
private theorem n10757_0_0j4 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10757_valid endpointValue10758_valid endpointPass10757_4
private theorem n10757_0_0j10 : SpanFeatureComponent (atomOwner ⟨10757,by decide⟩) 137 (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) (⟨60972409,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10757_valid endpointValue10758_valid endpointPass10757_10
theorem atomReplay10757 : Numerics.SpanFeatureBounds (atomOwner ⟨10757,by decide⟩) (atomSpan ⟨10757,by decide⟩) (atomLeft ⟨10757,by decide⟩) (atomRight ⟨10757,by decide⟩) := by
  have hs : atomSpan ⟨10757,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10757,by decide⟩ = (⟨3902148701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10757,by decide⟩ = (⟨60972409,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10757_0_0j0
  · exact n10757_0_0j1
  · exact n10757_0_0j2
  · exact n10757_0_0j3
  · exact n10757_0_0j4
  · exact n10757_0_0j5
  · exact n10757_0_0j6
  · exact n10757_0_0j7
  · exact n10757_0_0j8
  · exact n10757_0_0j9
  · exact n10757_0_0j10
private theorem n10758_0_0j0 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t0
private theorem n10758_0_0j1 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t1
private theorem n10758_0_0j2 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t2
private theorem n10758_0_0j3 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t3
private theorem n10758_0_0j5 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t5
private theorem n10758_0_0j6 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10758_0_0v (fun _ => activeSpan137) n10758_0_0t6
private theorem n10758_0_0j7 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t7
private theorem n10758_0_0j8 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t8
private theorem n10758_0_0j9 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10758_0_0v (by simp) n10758_0_0t9
private theorem n10758_0_0j4 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10758_valid endpointValue10759_valid endpointPass10758_4
private theorem n10758_0_0j10 : SpanFeatureComponent (atomOwner ⟨10758,by decide⟩) 137 (⟨60972409,88473600,by decide,by decide⟩ : ℚ) (⟨144530337,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10758_valid endpointValue10759_valid endpointPass10758_10
theorem atomReplay10758 : Numerics.SpanFeatureBounds (atomOwner ⟨10758,by decide⟩) (atomSpan ⟨10758,by decide⟩) (atomLeft ⟨10758,by decide⟩) (atomRight ⟨10758,by decide⟩) := by
  have hs : atomSpan ⟨10758,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10758,by decide⟩ = (⟨60972409,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10758,by decide⟩ = (⟨144530337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10758_0_0j0
  · exact n10758_0_0j1
  · exact n10758_0_0j2
  · exact n10758_0_0j3
  · exact n10758_0_0j4
  · exact n10758_0_0j5
  · exact n10758_0_0j6
  · exact n10758_0_0j7
  · exact n10758_0_0j8
  · exact n10758_0_0j9
  · exact n10758_0_0j10
private theorem n10759_0_0j0 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t0
private theorem n10759_0_0j1 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t1
private theorem n10759_0_0j2 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t2
private theorem n10759_0_0j3 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t3
private theorem n10759_0_0j5 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t5
private theorem n10759_0_0j6 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10759_0_0v (fun _ => activeSpan137) n10759_0_0t6
private theorem n10759_0_0j7 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t7
private theorem n10759_0_0j8 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t8
private theorem n10759_0_0j9 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10759_0_0v (by simp) n10759_0_0t9
private theorem n10759_0_0j4 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10759_valid endpointValue10760_valid endpointPass10759_4
private theorem n10759_0_0j10 : SpanFeatureComponent (atomOwner ⟨10759,by decide⟩) 137 (⟨144530337,209715200,by decide,by decide⟩ : ℚ) (⟨487800433,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10759_valid endpointValue10760_valid endpointPass10759_10
theorem atomReplay10759 : Numerics.SpanFeatureBounds (atomOwner ⟨10759,by decide⟩) (atomSpan ⟨10759,by decide⟩) (atomLeft ⟨10759,by decide⟩) (atomRight ⟨10759,by decide⟩) := by
  have hs : atomSpan ⟨10759,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10759,by decide⟩ = (⟨144530337,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10759,by decide⟩ = (⟨487800433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10759_0_0j0
  · exact n10759_0_0j1
  · exact n10759_0_0j2
  · exact n10759_0_0j3
  · exact n10759_0_0j4
  · exact n10759_0_0j5
  · exact n10759_0_0j6
  · exact n10759_0_0j7
  · exact n10759_0_0j8
  · exact n10759_0_0j9
  · exact n10759_0_0j10
private theorem n10760_0_0j0 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t0
private theorem n10760_0_0j1 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t1
private theorem n10760_0_0j2 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t2
private theorem n10760_0_0j3 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t3
private theorem n10760_0_0j5 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t5
private theorem n10760_0_0j6 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10760_0_0v (fun _ => activeSpan137) n10760_0_0t6
private theorem n10760_0_0j7 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t7
private theorem n10760_0_0j8 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t8
private theorem n10760_0_0j9 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10760_0_0v (by simp) n10760_0_0t9
private theorem n10760_0_0j4 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10760_valid endpointValue10761_valid endpointPass10760_4
private theorem n10760_0_0j10 : SpanFeatureComponent (atomOwner ⟨10760,by decide⟩) 137 (⟨487800433,707788800,by decide,by decide⟩ : ℚ) (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10760_valid endpointValue10761_valid endpointPass10760_10
theorem atomReplay10760 : Numerics.SpanFeatureBounds (atomOwner ⟨10760,by decide⟩) (atomSpan ⟨10760,by decide⟩) (atomLeft ⟨10760,by decide⟩) (atomRight ⟨10760,by decide⟩) := by
  have hs : atomSpan ⟨10760,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10760,by decide⟩ = (⟨487800433,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10760,by decide⟩ = (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10760_0_0j0
  · exact n10760_0_0j1
  · exact n10760_0_0j2
  · exact n10760_0_0j3
  · exact n10760_0_0j4
  · exact n10760_0_0j5
  · exact n10760_0_0j6
  · exact n10760_0_0j7
  · exact n10760_0_0j8
  · exact n10760_0_0j9
  · exact n10760_0_0j10
private theorem n10761_0_0j0 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t0
private theorem n10761_0_0j1 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t1
private theorem n10761_0_0j2 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t2
private theorem n10761_0_0j3 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t3
private theorem n10761_0_0j5 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t5
private theorem n10761_0_0j6 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10761_0_0v (fun _ => activeSpan137) n10761_0_0t6
private theorem n10761_0_0j7 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t7
private theorem n10761_0_0j8 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t8
private theorem n10761_0_0j9 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10761_0_0v (by simp) n10761_0_0t9
private theorem n10761_0_0j4 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10761_valid endpointValue10762_valid endpointPass10761_4
private theorem n10761_0_0j10 : SpanFeatureComponent (atomOwner ⟨10761,by decide⟩) 137 (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) (⟨4411,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10761_valid endpointValue10762_valid endpointPass10761_10
theorem atomReplay10761 : Numerics.SpanFeatureBounds (atomOwner ⟨10761,by decide⟩) (atomSpan ⟨10761,by decide⟩) (atomLeft ⟨10761,by decide⟩) (atomRight ⟨10761,by decide⟩) := by
  have hs : atomSpan ⟨10761,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10761,by decide⟩ = (⟨780497453,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10761,by decide⟩ = (⟨4411,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10761_0_0j0
  · exact n10761_0_0j1
  · exact n10761_0_0j2
  · exact n10761_0_0j3
  · exact n10761_0_0j4
  · exact n10761_0_0j5
  · exact n10761_0_0j6
  · exact n10761_0_0j7
  · exact n10761_0_0j8
  · exact n10761_0_0j9
  · exact n10761_0_0j10
private theorem n10762_0_0j0 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t0
private theorem n10762_0_0j1 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t1
private theorem n10762_0_0j2 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t2
private theorem n10762_0_0j3 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t3
private theorem n10762_0_0j5 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t5
private theorem n10762_0_0j6 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10762_0_0v (fun _ => activeSpan137) n10762_0_0t6
private theorem n10762_0_0j7 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t7
private theorem n10762_0_0j8 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t8
private theorem n10762_0_0j9 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10762_0_0v (by simp) n10762_0_0t9
private theorem n10762_0_0j4 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10762_valid endpointValue10763_valid endpointPass10762_4
private theorem n10762_0_0j10 : SpanFeatureComponent (atomOwner ⟨10762,by decide⟩) 137 (⟨4411,6400,by decide,by decide⟩ : ℚ) (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10762_valid endpointValue10763_valid endpointPass10762_10
theorem atomReplay10762 : Numerics.SpanFeatureBounds (atomOwner ⟨10762,by decide⟩) (atomSpan ⟨10762,by decide⟩) (atomLeft ⟨10762,by decide⟩) (atomRight ⟨10762,by decide⟩) := by
  have hs : atomSpan ⟨10762,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10762,by decide⟩ = (⟨4411,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10762,by decide⟩ = (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10762_0_0j0
  · exact n10762_0_0j1
  · exact n10762_0_0j2
  · exact n10762_0_0j3
  · exact n10762_0_0j4
  · exact n10762_0_0j5
  · exact n10762_0_0j6
  · exact n10762_0_0j7
  · exact n10762_0_0j8
  · exact n10762_0_0j9
  · exact n10762_0_0j10
private theorem n10763_0_0j0 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t0
private theorem n10763_0_0j1 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t1
private theorem n10763_0_0j2 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t2
private theorem n10763_0_0j3 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t3
private theorem n10763_0_0j5 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t5
private theorem n10763_0_0j6 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10763_0_0v (fun _ => activeSpan137) n10763_0_0t6
private theorem n10763_0_0j7 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t7
private theorem n10763_0_0j8 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t8
private theorem n10763_0_0j9 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10763_0_0v (by simp) n10763_0_0t9
private theorem n10763_0_0j4 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10763_valid endpointValue10764_valid endpointPass10763_4
private theorem n10763_0_0j10 : SpanFeatureComponent (atomOwner ⟨10763,by decide⟩) 137 (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) (⟨487841903,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10763_valid endpointValue10764_valid endpointPass10763_10
theorem atomReplay10763 : Numerics.SpanFeatureBounds (atomOwner ⟨10763,by decide⟩) (atomSpan ⟨10763,by decide⟩) (atomLeft ⟨10763,by decide⟩) (atomRight ⟨10763,by decide⟩) := by
  have hs : atomSpan ⟨10763,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10763,by decide⟩ = (⟨3902653151,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10763,by decide⟩ = (⟨487841903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10763_0_0j0
  · exact n10763_0_0j1
  · exact n10763_0_0j2
  · exact n10763_0_0j3
  · exact n10763_0_0j4
  · exact n10763_0_0j5
  · exact n10763_0_0j6
  · exact n10763_0_0j7
  · exact n10763_0_0j8
  · exact n10763_0_0j9
  · exact n10763_0_0j10
private theorem n10764_0_0j0 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t0
private theorem n10764_0_0j1 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t1
private theorem n10764_0_0j2 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t2
private theorem n10764_0_0j3 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t3
private theorem n10764_0_0j5 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t5
private theorem n10764_0_0j6 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10764_0_0v (fun _ => activeSpan137) n10764_0_0t6
private theorem n10764_0_0j7 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t7
private theorem n10764_0_0j8 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t8
private theorem n10764_0_0j9 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10764_0_0v (by simp) n10764_0_0t9
private theorem n10764_0_0j4 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10764_valid endpointValue10765_valid endpointPass10764_4
private theorem n10764_0_0j10 : SpanFeatureComponent (atomOwner ⟨10764,by decide⟩) 137 (⟨487841903,707788800,by decide,by decide⟩ : ℚ) (⟨144548767,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10764_valid endpointValue10765_valid endpointPass10764_10
theorem atomReplay10764 : Numerics.SpanFeatureBounds (atomOwner ⟨10764,by decide⟩) (atomSpan ⟨10764,by decide⟩) (atomLeft ⟨10764,by decide⟩) (atomRight ⟨10764,by decide⟩) := by
  have hs : atomSpan ⟨10764,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10764,by decide⟩ = (⟨487841903,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10764,by decide⟩ = (⟨144548767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10764_0_0j0
  · exact n10764_0_0j1
  · exact n10764_0_0j2
  · exact n10764_0_0j3
  · exact n10764_0_0j4
  · exact n10764_0_0j5
  · exact n10764_0_0j6
  · exact n10764_0_0j7
  · exact n10764_0_0j8
  · exact n10764_0_0j9
  · exact n10764_0_0j10
private theorem n10765_0_0j0 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t0
private theorem n10765_0_0j1 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t1
private theorem n10765_0_0j2 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t2
private theorem n10765_0_0j3 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t3
private theorem n10765_0_0j5 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t5
private theorem n10765_0_0j6 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10765_0_0v (fun _ => activeSpan137) n10765_0_0t6
private theorem n10765_0_0j7 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t7
private theorem n10765_0_0j8 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t8
private theorem n10765_0_0j9 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10765_0_0v (by simp) n10765_0_0t9
private theorem n10765_0_0j4 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10765_valid endpointValue10766_valid endpointPass10765_4
private theorem n10765_0_0j10 : SpanFeatureComponent (atomOwner ⟨10765,by decide⟩) 137 (⟨144548767,209715200,by decide,by decide⟩ : ℚ) (⟨2439311,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10765_valid endpointValue10766_valid endpointPass10765_10
theorem atomReplay10765 : Numerics.SpanFeatureBounds (atomOwner ⟨10765,by decide⟩) (atomSpan ⟨10765,by decide⟩) (atomLeft ⟨10765,by decide⟩) (atomRight ⟨10765,by decide⟩) := by
  have hs : atomSpan ⟨10765,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10765,by decide⟩ = (⟨144548767,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10765,by decide⟩ = (⟨2439311,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10765_0_0j0
  · exact n10765_0_0j1
  · exact n10765_0_0j2
  · exact n10765_0_0j3
  · exact n10765_0_0j4
  · exact n10765_0_0j5
  · exact n10765_0_0j6
  · exact n10765_0_0j7
  · exact n10765_0_0j8
  · exact n10765_0_0j9
  · exact n10765_0_0j10
private theorem n10766_0_0j0 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t0
private theorem n10766_0_0j1 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t1
private theorem n10766_0_0j2 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t2
private theorem n10766_0_0j3 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t3
private theorem n10766_0_0j5 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t5
private theorem n10766_0_0j6 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10766_0_0v (fun _ => activeSpan137) n10766_0_0t6
private theorem n10766_0_0j7 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t7
private theorem n10766_0_0j8 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t8
private theorem n10766_0_0j9 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10766_0_0v (by simp) n10766_0_0t9
private theorem n10766_0_0j4 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10766_valid endpointValue10767_valid endpointPass10766_4
private theorem n10766_0_0j10 : SpanFeatureComponent (atomOwner ⟨10766,by decide⟩) 137 (⟨2439311,3538944,by decide,by decide⟩ : ℚ) (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10766_valid endpointValue10767_valid endpointPass10766_10
theorem atomReplay10766 : Numerics.SpanFeatureBounds (atomOwner ⟨10766,by decide⟩) (atomSpan ⟨10766,by decide⟩) (atomLeft ⟨10766,by decide⟩) (atomRight ⟨10766,by decide⟩) := by
  have hs : atomSpan ⟨10766,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10766,by decide⟩ = (⟨2439311,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10766,by decide⟩ = (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10766_0_0j0
  · exact n10766_0_0j1
  · exact n10766_0_0j2
  · exact n10766_0_0j3
  · exact n10766_0_0j4
  · exact n10766_0_0j5
  · exact n10766_0_0j6
  · exact n10766_0_0j7
  · exact n10766_0_0j8
  · exact n10766_0_0j9
  · exact n10766_0_0j10
private theorem n10767_0_0j0 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t0
private theorem n10767_0_0j1 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t1
private theorem n10767_0_0j2 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t2
private theorem n10767_0_0j3 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t3
private theorem n10767_0_0j5 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t5
private theorem n10767_0_0j6 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10767_0_0v (fun _ => activeSpan137) n10767_0_0t6
private theorem n10767_0_0j7 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t7
private theorem n10767_0_0j8 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t8
private theorem n10767_0_0j9 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10767_0_0v (by simp) n10767_0_0t9
private theorem n10767_0_0j4 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10767_valid endpointValue10768_valid endpointPass10767_4
private theorem n10767_0_0j10 : SpanFeatureComponent (atomOwner ⟨10767,by decide⟩) 137 (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) (⟨18069711,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10767_valid endpointValue10768_valid endpointPass10767_10
theorem atomReplay10767 : Numerics.SpanFeatureBounds (atomOwner ⟨10767,by decide⟩) (atomSpan ⟨10767,by decide⟩) (atomLeft ⟨10767,by decide⟩) (atomRight ⟨10767,by decide⟩) := by
  have hs : atomSpan ⟨10767,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10767,by decide⟩ = (⟨3902977891,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10767,by decide⟩ = (⟨18069711,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10767_0_0j0
  · exact n10767_0_0j1
  · exact n10767_0_0j2
  · exact n10767_0_0j3
  · exact n10767_0_0j4
  · exact n10767_0_0j5
  · exact n10767_0_0j6
  · exact n10767_0_0j7
  · exact n10767_0_0j8
  · exact n10767_0_0j9
  · exact n10767_0_0j10
private theorem n10768_0_0j0 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t0
private theorem n10768_0_0j1 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t1
private theorem n10768_0_0j2 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t2
private theorem n10768_0_0j3 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t3
private theorem n10768_0_0j5 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t5
private theorem n10768_0_0j6 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10768_0_0v (fun _ => activeSpan137) n10768_0_0t6
private theorem n10768_0_0j7 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t7
private theorem n10768_0_0j8 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t8
private theorem n10768_0_0j9 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10768_0_0v (by simp) n10768_0_0t9
private theorem n10768_0_0j4 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10768_valid endpointValue10769_valid endpointPass10768_4
private theorem n10768_0_0j10 : SpanFeatureComponent (atomOwner ⟨10768,by decide⟩) 137 (⟨18069711,26214400,by decide,by decide⟩ : ℚ) (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10768_valid endpointValue10769_valid endpointPass10768_10
theorem atomReplay10768 : Numerics.SpanFeatureBounds (atomOwner ⟨10768,by decide⟩) (atomSpan ⟨10768,by decide⟩) (atomLeft ⟨10768,by decide⟩) (atomRight ⟨10768,by decide⟩) := by
  have hs : atomSpan ⟨10768,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10768,by decide⟩ = (⟨18069711,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10768,by decide⟩ = (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10768_0_0j0
  · exact n10768_0_0j1
  · exact n10768_0_0j2
  · exact n10768_0_0j3
  · exact n10768_0_0j4
  · exact n10768_0_0j5
  · exact n10768_0_0j6
  · exact n10768_0_0j7
  · exact n10768_0_0j8
  · exact n10768_0_0j9
  · exact n10768_0_0j10
private theorem n10769_0_0j0 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t0
private theorem n10769_0_0j1 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t1
private theorem n10769_0_0j2 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t2
private theorem n10769_0_0j3 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t3
private theorem n10769_0_0j5 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t5
private theorem n10769_0_0j6 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10769_0_0v (fun _ => activeSpan137) n10769_0_0t6
private theorem n10769_0_0j7 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t7
private theorem n10769_0_0j8 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t8
private theorem n10769_0_0j9 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10769_0_0v (by simp) n10769_0_0t9
private theorem n10769_0_0j4 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10769_valid endpointValue10770_valid endpointPass10769_4
private theorem n10769_0_0j10 : SpanFeatureComponent (atomOwner ⟨10769,by decide⟩) 137 (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) (⟨7623467,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10769_valid endpointValue10770_valid endpointPass10769_10
theorem atomReplay10769 : Numerics.SpanFeatureBounds (atomOwner ⟨10769,by decide⟩) (atomSpan ⟨10769,by decide⟩) (atomLeft ⟨10769,by decide⟩) (atomRight ⟨10769,by decide⟩) := by
  have hs : atomSpan ⟨10769,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10769,by decide⟩ = (⟨3903136649,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10769,by decide⟩ = (⟨7623467,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10769_0_0j0
  · exact n10769_0_0j1
  · exact n10769_0_0j2
  · exact n10769_0_0j3
  · exact n10769_0_0j4
  · exact n10769_0_0j5
  · exact n10769_0_0j6
  · exact n10769_0_0j7
  · exact n10769_0_0j8
  · exact n10769_0_0j9
  · exact n10769_0_0j10
private theorem n10770_0_0j0 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t0
private theorem n10770_0_0j1 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t1
private theorem n10770_0_0j2 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t2
private theorem n10770_0_0j3 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t3
private theorem n10770_0_0j5 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t5
private theorem n10770_0_0j6 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10770_0_0v (fun _ => activeSpan137) n10770_0_0t6
private theorem n10770_0_0j7 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t7
private theorem n10770_0_0j8 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t8
private theorem n10770_0_0j9 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10770_0_0v (by simp) n10770_0_0t9
private theorem n10770_0_0j4 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10770_valid endpointValue10771_valid endpointPass10770_4
private theorem n10770_0_0j10 : SpanFeatureComponent (atomOwner ⟨10770,by decide⟩) 137 (⟨7623467,11059200,by decide,by decide⟩ : ℚ) (⟨28913281,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10770_valid endpointValue10771_valid endpointPass10770_10
theorem atomReplay10770 : Numerics.SpanFeatureBounds (atomOwner ⟨10770,by decide⟩) (atomSpan ⟨10770,by decide⟩) (atomLeft ⟨10770,by decide⟩) (atomRight ⟨10770,by decide⟩) := by
  have hs : atomSpan ⟨10770,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10770,by decide⟩ = (⟨7623467,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10770,by decide⟩ = (⟨28913281,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10770_0_0j0
  · exact n10770_0_0j1
  · exact n10770_0_0j2
  · exact n10770_0_0j3
  · exact n10770_0_0j4
  · exact n10770_0_0j5
  · exact n10770_0_0j6
  · exact n10770_0_0j7
  · exact n10770_0_0j8
  · exact n10770_0_0j9
  · exact n10770_0_0j10
private theorem n10771_0_0j0 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t0
private theorem n10771_0_0j1 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t1
private theorem n10771_0_0j2 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t2
private theorem n10771_0_0j3 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t3
private theorem n10771_0_0j5 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t5
private theorem n10771_0_0j6 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10771_0_0v (fun _ => activeSpan137) n10771_0_0t6
private theorem n10771_0_0j7 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t7
private theorem n10771_0_0j8 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t8
private theorem n10771_0_0j9 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10771_0_0v (by simp) n10771_0_0t9
private theorem n10771_0_0j4 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10771_valid endpointValue10772_valid endpointPass10771_4
private theorem n10771_0_0j10 : SpanFeatureComponent (atomOwner ⟨10771,by decide⟩) 137 (⟨28913281,41943040,by decide,by decide⟩ : ℚ) (⟨487921267,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10771_valid endpointValue10772_valid endpointPass10771_10
theorem atomReplay10771 : Numerics.SpanFeatureBounds (atomOwner ⟨10771,by decide⟩) (atomSpan ⟨10771,by decide⟩) (atomLeft ⟨10771,by decide⟩) (atomRight ⟨10771,by decide⟩) := by
  have hs : atomSpan ⟨10771,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10771,by decide⟩ = (⟨28913281,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10771,by decide⟩ = (⟨487921267,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10771_0_0j0
  · exact n10771_0_0j1
  · exact n10771_0_0j2
  · exact n10771_0_0j3
  · exact n10771_0_0j4
  · exact n10771_0_0j5
  · exact n10771_0_0j6
  · exact n10771_0_0j7
  · exact n10771_0_0j8
  · exact n10771_0_0j9
  · exact n10771_0_0j10
private theorem n10772_0_0j0 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t0
private theorem n10772_0_0j1 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t1
private theorem n10772_0_0j2 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t2
private theorem n10772_0_0j3 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t3
private theorem n10772_0_0j5 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t5
private theorem n10772_0_0j6 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10772_0_0v (fun _ => activeSpan137) n10772_0_0t6
private theorem n10772_0_0j7 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t7
private theorem n10772_0_0j8 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t8
private theorem n10772_0_0j9 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10772_0_0v (by simp) n10772_0_0t9
private theorem n10772_0_0j4 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10772_valid endpointValue10773_valid endpointPass10772_4
private theorem n10772_0_0j10 : SpanFeatureComponent (atomOwner ⟨10772,by decide⟩) 137 (⟨487921267,707788800,by decide,by decide⟩ : ℚ) (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10772_valid endpointValue10773_valid endpointPass10772_10
theorem atomReplay10772 : Numerics.SpanFeatureBounds (atomOwner ⟨10772,by decide⟩) (atomSpan ⟨10772,by decide⟩) (atomLeft ⟨10772,by decide⟩) (atomRight ⟨10772,by decide⟩) := by
  have hs : atomSpan ⟨10772,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10772,by decide⟩ = (⟨487921267,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10772,by decide⟩ = (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10772_0_0j0
  · exact n10772_0_0j1
  · exact n10772_0_0j2
  · exact n10772_0_0j3
  · exact n10772_0_0j4
  · exact n10772_0_0j5
  · exact n10772_0_0j6
  · exact n10772_0_0j7
  · exact n10772_0_0j8
  · exact n10772_0_0j9
  · exact n10772_0_0j10
private theorem n10773_0_0j0 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t0
private theorem n10773_0_0j1 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t1
private theorem n10773_0_0j2 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t2
private theorem n10773_0_0j3 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t3
private theorem n10773_0_0j5 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t5
private theorem n10773_0_0j6 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10773_0_0v (fun _ => activeSpan137) n10773_0_0t6
private theorem n10773_0_0j7 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t7
private theorem n10773_0_0j8 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t8
private theorem n10773_0_0j9 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10773_0_0v (by simp) n10773_0_0t9
private theorem n10773_0_0j4 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10773_valid endpointValue10774_valid endpointPass10773_4
private theorem n10773_0_0j10 : SpanFeatureComponent (atomOwner ⟨10773,by decide⟩) 137 (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) (⟨2258983,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10773_valid endpointValue10774_valid endpointPass10773_10
theorem atomReplay10773 : Numerics.SpanFeatureBounds (atomOwner ⟨10773,by decide⟩) (atomSpan ⟨10773,by decide⟩) (atomLeft ⟨10773,by decide⟩) (atomRight ⟨10773,by decide⟩) := by
  have hs : atomSpan ⟨10773,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10773,by decide⟩ = (⟨3903446701,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10773,by decide⟩ = (⟨2258983,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10773_0_0j0
  · exact n10773_0_0j1
  · exact n10773_0_0j2
  · exact n10773_0_0j3
  · exact n10773_0_0j4
  · exact n10773_0_0j5
  · exact n10773_0_0j6
  · exact n10773_0_0j7
  · exact n10773_0_0j8
  · exact n10773_0_0j9
  · exact n10773_0_0j10
private theorem n10774_0_0j0 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t0
private theorem n10774_0_0j1 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t1
private theorem n10774_0_0j2 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t2
private theorem n10774_0_0j3 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t3
private theorem n10774_0_0j5 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t5
private theorem n10774_0_0j6 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10774_0_0v (fun _ => activeSpan137) n10774_0_0t6
private theorem n10774_0_0j7 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t7
private theorem n10774_0_0j8 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t8
private theorem n10774_0_0j9 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10774_0_0v (by simp) n10774_0_0t9
private theorem n10774_0_0j4 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10774_valid endpointValue10775_valid endpointPass10774_4
private theorem n10774_0_0j10 : SpanFeatureComponent (atomOwner ⟨10774,by decide⟩) 137 (⟨2258983,3276800,by decide,by decide⟩ : ℚ) (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10774_valid endpointValue10775_valid endpointPass10774_10
theorem atomReplay10774 : Numerics.SpanFeatureBounds (atomOwner ⟨10774,by decide⟩) (atomSpan ⟨10774,by decide⟩) (atomLeft ⟨10774,by decide⟩) (atomRight ⟨10774,by decide⟩) := by
  have hs : atomSpan ⟨10774,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10774,by decide⟩ = (⟨2258983,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10774,by decide⟩ = (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10774_0_0j0
  · exact n10774_0_0j1
  · exact n10774_0_0j2
  · exact n10774_0_0j3
  · exact n10774_0_0j4
  · exact n10774_0_0j5
  · exact n10774_0_0j6
  · exact n10774_0_0j7
  · exact n10774_0_0j8
  · exact n10774_0_0j9
  · exact n10774_0_0j10
private theorem n10775_0_0j0 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t0
private theorem n10775_0_0j1 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t1
private theorem n10775_0_0j2 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t2
private theorem n10775_0_0j3 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t3
private theorem n10775_0_0j5 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t5
private theorem n10775_0_0j6 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10775_0_0v (fun _ => activeSpan137) n10775_0_0t6
private theorem n10775_0_0j7 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t7
private theorem n10775_0_0j8 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t8
private theorem n10775_0_0j9 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10775_0_0v (by simp) n10775_0_0t9
private theorem n10775_0_0j4 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10775_valid endpointValue10776_valid endpointPass10775_4
private theorem n10775_0_0j10 : SpanFeatureComponent (atomOwner ⟨10775,by decide⟩) 137 (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) (⟨97591813,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10775_valid endpointValue10776_valid endpointPass10775_10
theorem atomReplay10775 : Numerics.SpanFeatureBounds (atomOwner ⟨10775,by decide⟩) (atomSpan ⟨10775,by decide⟩) (atomLeft ⟨10775,by decide⟩) (atomRight ⟨10775,by decide⟩) := by
  have hs : atomSpan ⟨10775,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10775,by decide⟩ = (⟨3903597899,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10775,by decide⟩ = (⟨97591813,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10775_0_0j0
  · exact n10775_0_0j1
  · exact n10775_0_0j2
  · exact n10775_0_0j3
  · exact n10775_0_0j4
  · exact n10775_0_0j5
  · exact n10775_0_0j6
  · exact n10775_0_0j7
  · exact n10775_0_0j8
  · exact n10775_0_0j9
  · exact n10775_0_0j10
private theorem n10776_0_0j0 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t0
private theorem n10776_0_0j1 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t1
private theorem n10776_0_0j2 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t2
private theorem n10776_0_0j3 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t3
private theorem n10776_0_0j5 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t5
private theorem n10776_0_0j6 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10776_0_0v (fun _ => activeSpan137) n10776_0_0t6
private theorem n10776_0_0j7 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t7
private theorem n10776_0_0j8 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t8
private theorem n10776_0_0j9 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10776_0_0v (by simp) n10776_0_0t9
private theorem n10776_0_0j4 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10776_valid endpointValue10777_valid endpointPass10776_4
private theorem n10776_0_0j10 : SpanFeatureComponent (atomOwner ⟨10776,by decide⟩) 137 (⟨97591813,141557760,by decide,by decide⟩ : ℚ) (⟨144583203,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10776_valid endpointValue10777_valid endpointPass10776_10
theorem atomReplay10776 : Numerics.SpanFeatureBounds (atomOwner ⟨10776,by decide⟩) (atomSpan ⟨10776,by decide⟩) (atomLeft ⟨10776,by decide⟩) (atomRight ⟨10776,by decide⟩) := by
  have hs : atomSpan ⟨10776,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10776,by decide⟩ = (⟨97591813,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10776,by decide⟩ = (⟨144583203,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10776_0_0j0
  · exact n10776_0_0j1
  · exact n10776_0_0j2
  · exact n10776_0_0j3
  · exact n10776_0_0j4
  · exact n10776_0_0j5
  · exact n10776_0_0j6
  · exact n10776_0_0j7
  · exact n10776_0_0j8
  · exact n10776_0_0j9
  · exact n10776_0_0j10
private theorem n10777_0_0j0 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t0
private theorem n10777_0_0j1 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t1
private theorem n10777_0_0j2 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t2
private theorem n10777_0_0j3 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t3
private theorem n10777_0_0j5 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t5
private theorem n10777_0_0j6 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10777_0_0v (fun _ => activeSpan137) n10777_0_0t6
private theorem n10777_0_0j7 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t7
private theorem n10777_0_0j8 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t8
private theorem n10777_0_0j9 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10777_0_0v (by simp) n10777_0_0t9
private theorem n10777_0_0j4 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10777_valid endpointValue10778_valid endpointPass10777_4
private theorem n10777_0_0j10 : SpanFeatureComponent (atomOwner ⟨10777,by decide⟩) 137 (⟨144583203,209715200,by decide,by decide⟩ : ℚ) (⟨953081,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10777_valid endpointValue10778_valid endpointPass10777_10
theorem atomReplay10777 : Numerics.SpanFeatureBounds (atomOwner ⟨10777,by decide⟩) (atomSpan ⟨10777,by decide⟩) (atomLeft ⟨10777,by decide⟩) (atomRight ⟨10777,by decide⟩) := by
  have hs : atomSpan ⟨10777,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10777,by decide⟩ = (⟨144583203,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10777,by decide⟩ = (⟨953081,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10777_0_0j0
  · exact n10777_0_0j1
  · exact n10777_0_0j2
  · exact n10777_0_0j3
  · exact n10777_0_0j4
  · exact n10777_0_0j5
  · exact n10777_0_0j6
  · exact n10777_0_0j7
  · exact n10777_0_0j8
  · exact n10777_0_0j9
  · exact n10777_0_0j10
private theorem n10778_0_0j0 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t0
private theorem n10778_0_0j1 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t1
private theorem n10778_0_0j2 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t2
private theorem n10778_0_0j3 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t3
private theorem n10778_0_0j5 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t5
private theorem n10778_0_0j6 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10778_0_0v (fun _ => activeSpan137) n10778_0_0t6
private theorem n10778_0_0j7 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t7
private theorem n10778_0_0j8 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t8
private theorem n10778_0_0j9 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10778_0_0v (by simp) n10778_0_0t9
private theorem n10778_0_0j4 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10778_valid endpointValue10779_valid endpointPass10778_4
private theorem n10778_0_0j10 : SpanFeatureComponent (atomOwner ⟨10778,by decide⟩) 137 (⟨953081,1382400,by decide,by decide⟩ : ℚ) (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10778_valid endpointValue10779_valid endpointPass10778_10
theorem atomReplay10778 : Numerics.SpanFeatureBounds (atomOwner ⟨10778,by decide⟩) (atomSpan ⟨10778,by decide⟩) (atomLeft ⟨10778,by decide⟩) (atomRight ⟨10778,by decide⟩) := by
  have hs : atomSpan ⟨10778,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10778,by decide⟩ = (⟨953081,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10778,by decide⟩ = (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10778_0_0j0
  · exact n10778_0_0j1
  · exact n10778_0_0j2
  · exact n10778_0_0j3
  · exact n10778_0_0j4
  · exact n10778_0_0j5
  · exact n10778_0_0j6
  · exact n10778_0_0j7
  · exact n10778_0_0j8
  · exact n10778_0_0j9
  · exact n10778_0_0j10
private theorem n10779_0_0j0 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t0
private theorem n10779_0_0j1 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t1
private theorem n10779_0_0j2 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t2
private theorem n10779_0_0j3 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t3
private theorem n10779_0_0j5 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t5
private theorem n10779_0_0j6 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10779_0_0v (fun _ => activeSpan137) n10779_0_0t6
private theorem n10779_0_0j7 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t7
private theorem n10779_0_0j8 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t8
private theorem n10779_0_0j9 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10779_0_0v (by simp) n10779_0_0t9
private theorem n10779_0_0j4 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10779_valid endpointValue10780_valid endpointPass10779_4
private theorem n10779_0_0j10 : SpanFeatureComponent (atomOwner ⟨10779,by decide⟩) 137 (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) (⟨18073909,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10779_valid endpointValue10780_valid endpointPass10779_10
theorem atomReplay10779 : Numerics.SpanFeatureBounds (atomOwner ⟨10779,by decide⟩) (atomSpan ⟨10779,by decide⟩) (atomLeft ⟨10779,by decide⟩) (atomRight ⟨10779,by decide⟩) := by
  have hs : atomSpan ⟨10779,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10779,by decide⟩ = (⟨3903892399,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10779,by decide⟩ = (⟨18073909,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10779_0_0j0
  · exact n10779_0_0j1
  · exact n10779_0_0j2
  · exact n10779_0_0j3
  · exact n10779_0_0j4
  · exact n10779_0_0j5
  · exact n10779_0_0j6
  · exact n10779_0_0j7
  · exact n10779_0_0j8
  · exact n10779_0_0j9
  · exact n10779_0_0j10
private theorem n10780_0_0j0 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t0
private theorem n10780_0_0j1 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t1
private theorem n10780_0_0j2 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t2
private theorem n10780_0_0j3 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t3
private theorem n10780_0_0j5 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t5
private theorem n10780_0_0j6 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10780_0_0v (fun _ => activeSpan137) n10780_0_0t6
private theorem n10780_0_0j7 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t7
private theorem n10780_0_0j8 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t8
private theorem n10780_0_0j9 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10780_0_0v (by simp) n10780_0_0t9
private theorem n10780_0_0j4 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10780_valid endpointValue10781_valid endpointPass10780_4
private theorem n10780_0_0j10 : SpanFeatureComponent (atomOwner ⟨10780,by decide⟩) 137 (⟨18073909,26214400,by decide,by decide⟩ : ℚ) (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10780_valid endpointValue10781_valid endpointPass10780_10
theorem atomReplay10780 : Numerics.SpanFeatureBounds (atomOwner ⟨10780,by decide⟩) (atomSpan ⟨10780,by decide⟩) (atomLeft ⟨10780,by decide⟩) (atomRight ⟨10780,by decide⟩) := by
  have hs : atomSpan ⟨10780,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10780,by decide⟩ = (⟨18073909,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10780,by decide⟩ = (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10780_0_0j0
  · exact n10780_0_0j1
  · exact n10780_0_0j2
  · exact n10780_0_0j3
  · exact n10780_0_0j4
  · exact n10780_0_0j5
  · exact n10780_0_0j6
  · exact n10780_0_0j7
  · exact n10780_0_0j8
  · exact n10780_0_0j9
  · exact n10780_0_0j10
private theorem n10781_0_0j0 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t0
private theorem n10781_0_0j1 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t1
private theorem n10781_0_0j2 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t2
private theorem n10781_0_0j3 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t3
private theorem n10781_0_0j5 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t5
private theorem n10781_0_0j6 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10781_0_0v (fun _ => activeSpan137) n10781_0_0t6
private theorem n10781_0_0j7 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t7
private theorem n10781_0_0j8 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t8
private theorem n10781_0_0j9 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10781_0_0v (by simp) n10781_0_0t9
private theorem n10781_0_0j4 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10781_valid endpointValue10782_valid endpointPass10781_4
private theorem n10781_0_0j10 : SpanFeatureComponent (atomOwner ⟨10781,by decide⟩) 137 (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) (⟨61001659,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10781_valid endpointValue10782_valid endpointPass10781_10
theorem atomReplay10781 : Numerics.SpanFeatureBounds (atomOwner ⟨10781,by decide⟩) (atomSpan ⟨10781,by decide⟩) (atomLeft ⟨10781,by decide⟩) (atomRight ⟨10781,by decide⟩) := by
  have hs : atomSpan ⟨10781,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10781,by decide⟩ = (⟨780807121,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10781,by decide⟩ = (⟨61001659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10781_0_0j0
  · exact n10781_0_0j1
  · exact n10781_0_0j2
  · exact n10781_0_0j3
  · exact n10781_0_0j4
  · exact n10781_0_0j5
  · exact n10781_0_0j6
  · exact n10781_0_0j7
  · exact n10781_0_0j8
  · exact n10781_0_0j9
  · exact n10781_0_0j10
private theorem n10782_0_0j0 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t0
private theorem n10782_0_0j1 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t1
private theorem n10782_0_0j2 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t2
private theorem n10782_0_0j3 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t3
private theorem n10782_0_0j5 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t5
private theorem n10782_0_0j6 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10782_0_0v (fun _ => activeSpan137) n10782_0_0t6
private theorem n10782_0_0j7 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t7
private theorem n10782_0_0j8 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t8
private theorem n10782_0_0j9 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10782_0_0v (by simp) n10782_0_0t9
private theorem n10782_0_0j4 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10782_valid endpointValue10783_valid endpointPass10782_4
private theorem n10782_0_0j10 : SpanFeatureComponent (atomOwner ⟨10782,by decide⟩) 137 (⟨61001659,88473600,by decide,by decide⟩ : ℚ) (⟨144599113,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10782_valid endpointValue10783_valid endpointPass10782_10
theorem atomReplay10782 : Numerics.SpanFeatureBounds (atomOwner ⟨10782,by decide⟩) (atomSpan ⟨10782,by decide⟩) (atomLeft ⟨10782,by decide⟩) (atomRight ⟨10782,by decide⟩) := by
  have hs : atomSpan ⟨10782,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10782,by decide⟩ = (⟨61001659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10782,by decide⟩ = (⟨144599113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10782_0_0j0
  · exact n10782_0_0j1
  · exact n10782_0_0j2
  · exact n10782_0_0j3
  · exact n10782_0_0j4
  · exact n10782_0_0j5
  · exact n10782_0_0j6
  · exact n10782_0_0j7
  · exact n10782_0_0j8
  · exact n10782_0_0j9
  · exact n10782_0_0j10
private theorem n10783_0_0j0 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t0
private theorem n10783_0_0j1 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t1
private theorem n10783_0_0j2 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t2
private theorem n10783_0_0j3 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t3
private theorem n10783_0_0j5 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t5
private theorem n10783_0_0j6 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10783_0_0v (fun _ => activeSpan137) n10783_0_0t6
private theorem n10783_0_0j7 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t7
private theorem n10783_0_0j8 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t8
private theorem n10783_0_0j9 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10783_0_0v (by simp) n10783_0_0t9
private theorem n10783_0_0j4 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10783_valid endpointValue10784_valid endpointPass10783_4
private theorem n10783_0_0j10 : SpanFeatureComponent (atomOwner ⟨10783,by decide⟩) 137 (⟨144599113,209715200,by decide,by decide⟩ : ℚ) (⟨488030653,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10783_valid endpointValue10784_valid endpointPass10783_10
theorem atomReplay10783 : Numerics.SpanFeatureBounds (atomOwner ⟨10783,by decide⟩) (atomSpan ⟨10783,by decide⟩) (atomLeft ⟨10783,by decide⟩) (atomRight ⟨10783,by decide⟩) := by
  have hs : atomSpan ⟨10783,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10783,by decide⟩ = (⟨144599113,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10783,by decide⟩ = (⟨488030653,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10783_0_0j0
  · exact n10783_0_0j1
  · exact n10783_0_0j2
  · exact n10783_0_0j3
  · exact n10783_0_0j4
  · exact n10783_0_0j5
  · exact n10783_0_0j6
  · exact n10783_0_0j7
  · exact n10783_0_0j8
  · exact n10783_0_0j9
  · exact n10783_0_0j10

theorem replayPart336 : CoversIndices AtomReplayed 10752 10784 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10752 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10752
  · intro h
    exact atomReplay10753
  · intro h
    exact atomReplay10754
  · intro h
    exact atomReplay10755
  · intro h
    exact atomReplay10756
  · intro h
    exact atomReplay10757
  · intro h
    exact atomReplay10758
  · intro h
    exact atomReplay10759
  · intro h
    exact atomReplay10760
  · intro h
    exact atomReplay10761
  · intro h
    exact atomReplay10762
  · intro h
    exact atomReplay10763
  · intro h
    exact atomReplay10764
  · intro h
    exact atomReplay10765
  · intro h
    exact atomReplay10766
  · intro h
    exact atomReplay10767
  · intro h
    exact atomReplay10768
  · intro h
    exact atomReplay10769
  · intro h
    exact atomReplay10770
  · intro h
    exact atomReplay10771
  · intro h
    exact atomReplay10772
  · intro h
    exact atomReplay10773
  · intro h
    exact atomReplay10774
  · intro h
    exact atomReplay10775
  · intro h
    exact atomReplay10776
  · intro h
    exact atomReplay10777
  · intro h
    exact atomReplay10778
  · intro h
    exact atomReplay10779
  · intro h
    exact atomReplay10780
  · intro h
    exact atomReplay10781
  · intro h
    exact atomReplay10782
  · intro h
    exact atomReplay10783
end Frankl.CertificateFeature
