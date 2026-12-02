import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part323
import Frankl.CertificateFeatureReplay.Part321
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10336_0_0j0 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t0
private theorem n10336_0_0j1 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t1
private theorem n10336_0_0j2 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t2
private theorem n10336_0_0j3 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t3
private theorem n10336_0_0j5 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t5
private theorem n10336_0_0j6 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10336_0_0v (fun _ => activeSpan137) n10336_0_0t6
private theorem n10336_0_0j7 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t7
private theorem n10336_0_0j8 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t8
private theorem n10336_0_0j9 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10336_0_0v (by simp) n10336_0_0t9
private theorem n10336_0_0j4 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10336_valid endpointValue10337_valid endpointPass10336_4
private theorem n10336_0_0j10 : SpanFeatureComponent (atomOwner ⟨10336,by decide⟩) 137 (⟨484932437,707788800,by decide,by decide⟩ : ℚ) (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10336_valid endpointValue10337_valid endpointPass10336_10
theorem atomReplay10336 : Numerics.SpanFeatureBounds (atomOwner ⟨10336,by decide⟩) (atomSpan ⟨10336,by decide⟩) (atomLeft ⟨10336,by decide⟩) (atomRight ⟨10336,by decide⟩) := by
  have hs : atomSpan ⟨10336,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10336,by decide⟩ = (⟨484932437,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10336,by decide⟩ = (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10336_0_0j0
  · exact n10336_0_0j1
  · exact n10336_0_0j2
  · exact n10336_0_0j3
  · exact n10336_0_0j4
  · exact n10336_0_0j5
  · exact n10336_0_0j6
  · exact n10336_0_0j7
  · exact n10336_0_0j8
  · exact n10336_0_0j9
  · exact n10336_0_0j10
private theorem n10337_0_0j0 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t0
private theorem n10337_0_0j1 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t1
private theorem n10337_0_0j2 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t2
private theorem n10337_0_0j3 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t3
private theorem n10337_0_0j5 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t5
private theorem n10337_0_0j6 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10337_0_0v (fun _ => activeSpan137) n10337_0_0t6
private theorem n10337_0_0j7 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t7
private theorem n10337_0_0j8 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t8
private theorem n10337_0_0j9 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10337_0_0v (by simp) n10337_0_0t9
private theorem n10337_0_0j4 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10337_valid endpointValue10338_valid endpointPass10337_4
private theorem n10337_0_0j10 : SpanFeatureComponent (atomOwner ⟨10337,by decide⟩) 137 (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) (⟨143685163,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10337_valid endpointValue10338_valid endpointPass10337_10
theorem atomReplay10337 : Numerics.SpanFeatureBounds (atomOwner ⟨10337,by decide⟩) (atomSpan ⟨10337,by decide⟩) (atomLeft ⟨10337,by decide⟩) (atomRight ⟨10337,by decide⟩) := by
  have hs : atomSpan ⟨10337,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10337,by decide⟩ = (⟨31035834667,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10337,by decide⟩ = (⟨143685163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10337_0_0j0
  · exact n10337_0_0j1
  · exact n10337_0_0j2
  · exact n10337_0_0j3
  · exact n10337_0_0j4
  · exact n10337_0_0j5
  · exact n10337_0_0j6
  · exact n10337_0_0j7
  · exact n10337_0_0j8
  · exact n10337_0_0j9
  · exact n10337_0_0j10
private theorem n10338_0_0j0 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t0
private theorem n10338_0_0j1 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t1
private theorem n10338_0_0j2 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t2
private theorem n10338_0_0j3 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t3
private theorem n10338_0_0j5 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t5
private theorem n10338_0_0j6 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10338_0_0v (fun _ => activeSpan137) n10338_0_0t6
private theorem n10338_0_0j7 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t7
private theorem n10338_0_0j8 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t8
private theorem n10338_0_0j9 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10338_0_0v (by simp) n10338_0_0t9
private theorem n10338_0_0j4 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10338_valid endpointValue10339_valid endpointPass10338_4
private theorem n10338_0_0j10 : SpanFeatureComponent (atomOwner ⟨10338,by decide⟩) 137 (⟨143685163,209715200,by decide,by decide⟩ : ℚ) (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10338_valid endpointValue10339_valid endpointPass10338_10
theorem atomReplay10338 : Numerics.SpanFeatureBounds (atomOwner ⟨10338,by decide⟩) (atomSpan ⟨10338,by decide⟩) (atomLeft ⟨10338,by decide⟩) (atomRight ⟨10338,by decide⟩) := by
  have hs : atomSpan ⟨10338,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10338,by decide⟩ = (⟨143685163,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10338,by decide⟩ = (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10338_0_0j0
  · exact n10338_0_0j1
  · exact n10338_0_0j2
  · exact n10338_0_0j3
  · exact n10338_0_0j4
  · exact n10338_0_0j5
  · exact n10338_0_0j6
  · exact n10338_0_0j7
  · exact n10338_0_0j8
  · exact n10338_0_0j9
  · exact n10338_0_0j10
private theorem n10339_0_0j0 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t0
private theorem n10339_0_0j1 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t1
private theorem n10339_0_0j2 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t2
private theorem n10339_0_0j3 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t3
private theorem n10339_0_0j5 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t5
private theorem n10339_0_0j6 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10339_0_0v (fun _ => activeSpan137) n10339_0_0t6
private theorem n10339_0_0j7 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t7
private theorem n10339_0_0j8 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t8
private theorem n10339_0_0j9 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10339_0_0v (by simp) n10339_0_0t9
private theorem n10339_0_0j4 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10339_valid endpointValue10340_valid endpointPass10339_4
private theorem n10339_0_0j10 : SpanFeatureComponent (atomOwner ⟨10339,by decide⟩) 137 (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) (⟨7577227,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10339_valid endpointValue10340_valid endpointPass10339_10
theorem atomReplay10339 : Numerics.SpanFeatureBounds (atomOwner ⟨10339,by decide⟩) (atomSpan ⟨10339,by decide⟩) (atomLeft ⟨10339,by decide⟩) (atomRight ⟨10339,by decide⟩) := by
  have hs : atomSpan ⟨10339,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10339,by decide⟩ = (⟨6207231517,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10339,by decide⟩ = (⟨7577227,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10339_0_0j0
  · exact n10339_0_0j1
  · exact n10339_0_0j2
  · exact n10339_0_0j3
  · exact n10339_0_0j4
  · exact n10339_0_0j5
  · exact n10339_0_0j6
  · exact n10339_0_0j7
  · exact n10339_0_0j8
  · exact n10339_0_0j9
  · exact n10339_0_0j10
private theorem n10340_0_0j0 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t0
private theorem n10340_0_0j1 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t1
private theorem n10340_0_0j2 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t2
private theorem n10340_0_0j3 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t3
private theorem n10340_0_0j5 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t5
private theorem n10340_0_0j6 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10340_0_0v (fun _ => activeSpan137) n10340_0_0t6
private theorem n10340_0_0j7 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t7
private theorem n10340_0_0j8 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t8
private theorem n10340_0_0j9 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10340_0_0v (by simp) n10340_0_0t9
private theorem n10340_0_0j4 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10340_valid endpointValue10341_valid endpointPass10340_4
private theorem n10340_0_0j10 : SpanFeatureComponent (atomOwner ⟨10340,by decide⟩) 137 (⟨7577227,11059200,by decide,by decide⟩ : ℚ) (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10340_valid endpointValue10341_valid endpointPass10340_10
theorem atomReplay10340 : Numerics.SpanFeatureBounds (atomOwner ⟨10340,by decide⟩) (atomSpan ⟨10340,by decide⟩) (atomLeft ⟨10340,by decide⟩) (atomRight ⟨10340,by decide⟩) := by
  have hs : atomSpan ⟨10340,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10340,by decide⟩ = (⟨7577227,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10340,by decide⟩ = (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10340_0_0j0
  · exact n10340_0_0j1
  · exact n10340_0_0j2
  · exact n10340_0_0j3
  · exact n10340_0_0j4
  · exact n10340_0_0j5
  · exact n10340_0_0j6
  · exact n10340_0_0j7
  · exact n10340_0_0j8
  · exact n10340_0_0j9
  · exact n10340_0_0j10
private theorem n10341_0_0j0 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t0
private theorem n10341_0_0j1 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t1
private theorem n10341_0_0j2 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t2
private theorem n10341_0_0j3 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t3
private theorem n10341_0_0j5 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t5
private theorem n10341_0_0j6 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10341_0_0v (fun _ => activeSpan137) n10341_0_0t6
private theorem n10341_0_0j7 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t7
private theorem n10341_0_0j8 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t8
private theorem n10341_0_0j9 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10341_0_0v (by simp) n10341_0_0t9
private theorem n10341_0_0j4 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10341_valid endpointValue10342_valid endpointPass10341_4
private theorem n10341_0_0j10 : SpanFeatureComponent (atomOwner ⟨10341,by decide⟩) 137 (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10341_valid endpointValue10342_valid endpointPass10341_10
theorem atomReplay10341 : Numerics.SpanFeatureBounds (atomOwner ⟨10341,by decide⟩) (atomSpan ⟨10341,by decide⟩) (atomLeft ⟨10341,by decide⟩) (atomRight ⟨10341,by decide⟩) := by
  have hs : atomSpan ⟨10341,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10341,by decide⟩ = (⟨1149499549,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10341,by decide⟩ = (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10341_0_0j0
  · exact n10341_0_0j1
  · exact n10341_0_0j2
  · exact n10341_0_0j3
  · exact n10341_0_0j4
  · exact n10341_0_0j5
  · exact n10341_0_0j6
  · exact n10341_0_0j7
  · exact n10341_0_0j8
  · exact n10341_0_0j9
  · exact n10341_0_0j10
private theorem n10342_0_0j0 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t0
private theorem n10342_0_0j1 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t1
private theorem n10342_0_0j2 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t2
private theorem n10342_0_0j3 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t3
private theorem n10342_0_0j5 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t5
private theorem n10342_0_0j6 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10342_0_0v (fun _ => activeSpan137) n10342_0_0t6
private theorem n10342_0_0j7 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t7
private theorem n10342_0_0j8 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t8
private theorem n10342_0_0j9 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10342_0_0v (by simp) n10342_0_0t9
private theorem n10342_0_0j4 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10342_valid endpointValue10343_valid endpointPass10342_4
private theorem n10342_0_0j10 : SpanFeatureComponent (atomOwner ⟨10342,by decide⟩) 137 (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10342_valid endpointValue10343_valid endpointPass10342_10
theorem atomReplay10342 : Numerics.SpanFeatureBounds (atomOwner ⟨10342,by decide⟩) (atomSpan ⟨10342,by decide⟩) (atomLeft ⟨10342,by decide⟩) (atomRight ⟨10342,by decide⟩) := by
  have hs : atomSpan ⟨10342,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10342,by decide⟩ = (⟨3879581959,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10342,by decide⟩ = (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10342_0_0j0
  · exact n10342_0_0j1
  · exact n10342_0_0j2
  · exact n10342_0_0j3
  · exact n10342_0_0j4
  · exact n10342_0_0j5
  · exact n10342_0_0j6
  · exact n10342_0_0j7
  · exact n10342_0_0j8
  · exact n10342_0_0j9
  · exact n10342_0_0j10
private theorem n10343_0_0j0 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t0
private theorem n10343_0_0j1 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t1
private theorem n10343_0_0j2 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t2
private theorem n10343_0_0j3 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t3
private theorem n10343_0_0j5 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t5
private theorem n10343_0_0j6 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10343_0_0v (fun _ => activeSpan137) n10343_0_0t6
private theorem n10343_0_0j7 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t7
private theorem n10343_0_0j8 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t8
private theorem n10343_0_0j9 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10343_0_0v (by simp) n10343_0_0t9
private theorem n10343_0_0j4 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10343_valid endpointValue10344_valid endpointPass10343_4
private theorem n10343_0_0j10 : SpanFeatureComponent (atomOwner ⟨10343,by decide⟩) 137 (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) (⟨718449,1048576,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10343_valid endpointValue10344_valid endpointPass10343_10
theorem atomReplay10343 : Numerics.SpanFeatureBounds (atomOwner ⟨10343,by decide⟩) (atomSpan ⟨10343,by decide⟩) (atomLeft ⟨10343,by decide⟩) (atomRight ⟨10343,by decide⟩) := by
  have hs : atomSpan ⟨10343,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10343,by decide⟩ = (⟨31036825333,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10343,by decide⟩ = (⟨718449,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10343_0_0j0
  · exact n10343_0_0j1
  · exact n10343_0_0j2
  · exact n10343_0_0j3
  · exact n10343_0_0j4
  · exact n10343_0_0j5
  · exact n10343_0_0j6
  · exact n10343_0_0j7
  · exact n10343_0_0j8
  · exact n10343_0_0j9
  · exact n10343_0_0j10
private theorem n10344_0_0j0 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t0
private theorem n10344_0_0j1 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t1
private theorem n10344_0_0j2 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t2
private theorem n10344_0_0j3 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t3
private theorem n10344_0_0j5 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t5
private theorem n10344_0_0j6 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10344_0_0v (fun _ => activeSpan137) n10344_0_0t6
private theorem n10344_0_0j7 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t7
private theorem n10344_0_0j8 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t8
private theorem n10344_0_0j9 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10344_0_0v (by simp) n10344_0_0t9
private theorem n10344_0_0j4 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10344_valid endpointValue10345_valid endpointPass10344_4
private theorem n10344_0_0j10 : SpanFeatureComponent (atomOwner ⟨10344,by decide⟩) 137 (⟨718449,1048576,by decide,by decide⟩ : ℚ) (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10344_valid endpointValue10345_valid endpointPass10344_10
theorem atomReplay10344 : Numerics.SpanFeatureBounds (atomOwner ⟨10344,by decide⟩) (atomSpan ⟨10344,by decide⟩) (atomLeft ⟨10344,by decide⟩) (atomRight ⟨10344,by decide⟩) := by
  have hs : atomSpan ⟨10344,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10344,by decide⟩ = (⟨718449,1048576,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10344,by decide⟩ = (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10344_0_0j0
  · exact n10344_0_0j1
  · exact n10344_0_0j2
  · exact n10344_0_0j3
  · exact n10344_0_0j4
  · exact n10344_0_0j5
  · exact n10344_0_0j6
  · exact n10344_0_0j7
  · exact n10344_0_0j8
  · exact n10344_0_0j9
  · exact n10344_0_0j10
private theorem n10345_0_0j0 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t0
private theorem n10345_0_0j1 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t1
private theorem n10345_0_0j2 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t2
private theorem n10345_0_0j3 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t3
private theorem n10345_0_0j5 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t5
private theorem n10345_0_0j6 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10345_0_0v (fun _ => activeSpan137) n10345_0_0t6
private theorem n10345_0_0j7 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t7
private theorem n10345_0_0j8 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t8
private theorem n10345_0_0j9 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10345_0_0v (by simp) n10345_0_0t9
private theorem n10345_0_0j4 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10345_valid endpointValue10346_valid endpointPass10345_4
private theorem n10345_0_0j10 : SpanFeatureComponent (atomOwner ⟨10345,by decide⟩) 137 (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10345_valid endpointValue10346_valid endpointPass10345_10
theorem atomReplay10345 : Numerics.SpanFeatureBounds (atomOwner ⟨10345,by decide⟩) (atomSpan ⟨10345,by decide⟩) (atomLeft ⟨10345,by decide⟩) (atomRight ⟨10345,by decide⟩) := by
  have hs : atomSpan ⟨10345,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10345,by decide⟩ = (⟨31037170067,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10345,by decide⟩ = (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10345_0_0j0
  · exact n10345_0_0j1
  · exact n10345_0_0j2
  · exact n10345_0_0j3
  · exact n10345_0_0j4
  · exact n10345_0_0j5
  · exact n10345_0_0j6
  · exact n10345_0_0j7
  · exact n10345_0_0j8
  · exact n10345_0_0j9
  · exact n10345_0_0j10
private theorem n10346_0_0j0 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t0
private theorem n10346_0_0j1 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t1
private theorem n10346_0_0j2 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t2
private theorem n10346_0_0j3 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t3
private theorem n10346_0_0j5 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t5
private theorem n10346_0_0j6 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10346_0_0v (fun _ => activeSpan137) n10346_0_0t6
private theorem n10346_0_0j7 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t7
private theorem n10346_0_0j8 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t8
private theorem n10346_0_0j9 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10346_0_0v (by simp) n10346_0_0t9
private theorem n10346_0_0j4 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10346_valid endpointValue10347_valid endpointPass10346_4
private theorem n10346_0_0j10 : SpanFeatureComponent (atomOwner ⟨10346,by decide⟩) 137 (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10346_valid endpointValue10347_valid endpointPass10346_10
theorem atomReplay10346 : Numerics.SpanFeatureBounds (atomOwner ⟨10346,by decide⟩) (atomSpan ⟨10346,by decide⟩) (atomLeft ⟨10346,by decide⟩) (atomRight ⟨10346,by decide⟩) := by
  have hs : atomSpan ⟨10346,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10346,by decide⟩ = (⟨3879668141,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10346,by decide⟩ = (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10346_0_0j0
  · exact n10346_0_0j1
  · exact n10346_0_0j2
  · exact n10346_0_0j3
  · exact n10346_0_0j4
  · exact n10346_0_0j5
  · exact n10346_0_0j6
  · exact n10346_0_0j7
  · exact n10346_0_0j8
  · exact n10346_0_0j9
  · exact n10346_0_0j10
private theorem n10347_0_0j0 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t0
private theorem n10347_0_0j1 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t1
private theorem n10347_0_0j2 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t2
private theorem n10347_0_0j3 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t3
private theorem n10347_0_0j5 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t5
private theorem n10347_0_0j6 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10347_0_0v (fun _ => activeSpan137) n10347_0_0t6
private theorem n10347_0_0j7 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t7
private theorem n10347_0_0j8 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t8
private theorem n10347_0_0j9 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10347_0_0v (by simp) n10347_0_0t9
private theorem n10347_0_0j4 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10347_valid endpointValue10348_valid endpointPass10347_4
private theorem n10347_0_0j10 : SpanFeatureComponent (atomOwner ⟨10347,by decide⟩) 137 (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) (⟨60620509,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10347_valid endpointValue10348_valid endpointPass10347_10
theorem atomReplay10347 : Numerics.SpanFeatureBounds (atomOwner ⟨10347,by decide⟩) (atomSpan ⟨10347,by decide⟩) (atomLeft ⟨10347,by decide⟩) (atomRight ⟨10347,by decide⟩) := by
  have hs : atomSpan ⟨10347,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10347,by decide⟩ = (⟨1149537851,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10347,by decide⟩ = (⟨60620509,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10347_0_0j0
  · exact n10347_0_0j1
  · exact n10347_0_0j2
  · exact n10347_0_0j3
  · exact n10347_0_0j4
  · exact n10347_0_0j5
  · exact n10347_0_0j6
  · exact n10347_0_0j7
  · exact n10347_0_0j8
  · exact n10347_0_0j9
  · exact n10347_0_0j10
private theorem n10348_0_0j0 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t0
private theorem n10348_0_0j1 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t1
private theorem n10348_0_0j2 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t2
private theorem n10348_0_0j3 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t3
private theorem n10348_0_0j5 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t5
private theorem n10348_0_0j6 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10348_0_0v (fun _ => activeSpan137) n10348_0_0t6
private theorem n10348_0_0j7 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t7
private theorem n10348_0_0j8 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t8
private theorem n10348_0_0j9 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10348_0_0v (by simp) n10348_0_0t9
private theorem n10348_0_0j4 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10348_valid endpointValue10349_valid endpointPass10348_4
private theorem n10348_0_0j10 : SpanFeatureComponent (atomOwner ⟨10348,by decide⟩) 137 (⟨60620509,88473600,by decide,by decide⟩ : ℚ) (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10348_valid endpointValue10349_valid endpointPass10348_10
theorem atomReplay10348 : Numerics.SpanFeatureBounds (atomOwner ⟨10348,by decide⟩) (atomSpan ⟨10348,by decide⟩) (atomLeft ⟨10348,by decide⟩) (atomRight ⟨10348,by decide⟩) := by
  have hs : atomSpan ⟨10348,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10348,by decide⟩ = (⟨60620509,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10348,by decide⟩ = (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10348_0_0j0
  · exact n10348_0_0j1
  · exact n10348_0_0j2
  · exact n10348_0_0j3
  · exact n10348_0_0j4
  · exact n10348_0_0j5
  · exact n10348_0_0j6
  · exact n10348_0_0j7
  · exact n10348_0_0j8
  · exact n10348_0_0j9
  · exact n10348_0_0j10
private theorem n10349_0_0j0 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t0
private theorem n10349_0_0j1 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t1
private theorem n10349_0_0j2 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t2
private theorem n10349_0_0j3 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t3
private theorem n10349_0_0j5 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t5
private theorem n10349_0_0j6 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10349_0_0v (fun _ => activeSpan137) n10349_0_0t6
private theorem n10349_0_0j7 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t7
private theorem n10349_0_0j8 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t8
private theorem n10349_0_0j9 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10349_0_0v (by simp) n10349_0_0t9
private theorem n10349_0_0j4 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10349_valid endpointValue10350_valid endpointPass10349_4
private theorem n10349_0_0j10 : SpanFeatureComponent (atomOwner ⟨10349,by decide⟩) 137 (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) (⟨143694737,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10349_valid endpointValue10350_valid endpointPass10349_10
theorem atomReplay10349 : Numerics.SpanFeatureBounds (atomOwner ⟨10349,by decide⟩) (atomSpan ⟨10349,by decide⟩) (atomLeft ⟨10349,by decide⟩) (atomRight ⟨10349,by decide⟩) := by
  have hs : atomSpan ⟨10349,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10349,by decide⟩ = (⟨6207576203,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10349,by decide⟩ = (⟨143694737,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10349_0_0j0
  · exact n10349_0_0j1
  · exact n10349_0_0j2
  · exact n10349_0_0j3
  · exact n10349_0_0j4
  · exact n10349_0_0j5
  · exact n10349_0_0j6
  · exact n10349_0_0j7
  · exact n10349_0_0j8
  · exact n10349_0_0j9
  · exact n10349_0_0j10
private theorem n10350_0_0j0 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t0
private theorem n10350_0_0j1 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t1
private theorem n10350_0_0j2 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t2
private theorem n10350_0_0j3 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t3
private theorem n10350_0_0j5 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t5
private theorem n10350_0_0j6 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10350_0_0v (fun _ => activeSpan137) n10350_0_0t6
private theorem n10350_0_0j7 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t7
private theorem n10350_0_0j8 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t8
private theorem n10350_0_0j9 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10350_0_0v (by simp) n10350_0_0t9
private theorem n10350_0_0j4 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10350_valid endpointValue10351_valid endpointPass10350_4
private theorem n10350_0_0j10 : SpanFeatureComponent (atomOwner ⟨10350,by decide⟩) 137 (⟨143694737,209715200,by decide,by decide⟩ : ℚ) (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10350_valid endpointValue10351_valid endpointPass10350_10
theorem atomReplay10350 : Numerics.SpanFeatureBounds (atomOwner ⟨10350,by decide⟩) (atomSpan ⟨10350,by decide⟩) (atomLeft ⟨10350,by decide⟩) (atomRight ⟨10350,by decide⟩) := by
  have hs : atomSpan ⟨10350,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10350,by decide⟩ = (⟨143694737,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10350,by decide⟩ = (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10350_0_0j0
  · exact n10350_0_0j1
  · exact n10350_0_0j2
  · exact n10350_0_0j3
  · exact n10350_0_0j4
  · exact n10350_0_0j5
  · exact n10350_0_0j6
  · exact n10350_0_0j7
  · exact n10350_0_0j8
  · exact n10350_0_0j9
  · exact n10350_0_0j10
private theorem n10351_0_0j0 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t0
private theorem n10351_0_0j1 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t1
private theorem n10351_0_0j2 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t2
private theorem n10351_0_0j3 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t3
private theorem n10351_0_0j5 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t5
private theorem n10351_0_0j6 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10351_0_0v (fun _ => activeSpan137) n10351_0_0t6
private theorem n10351_0_0j7 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t7
private theorem n10351_0_0j8 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t8
private theorem n10351_0_0j9 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10351_0_0v (by simp) n10351_0_0t9
private theorem n10351_0_0j4 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10351_valid endpointValue10352_valid endpointPass10351_4
private theorem n10351_0_0j10 : SpanFeatureComponent (atomOwner ⟨10351,by decide⟩) 137 (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) (⟨484975513,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10351_valid endpointValue10352_valid endpointPass10351_10
theorem atomReplay10351 : Numerics.SpanFeatureBounds (atomOwner ⟨10351,by decide⟩) (atomSpan ⟨10351,by decide⟩) (atomLeft ⟨10351,by decide⟩) (atomRight ⟨10351,by decide⟩) := by
  have hs : atomSpan ⟨10351,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10351,by decide⟩ = (⟨31038247133,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10351,by decide⟩ = (⟨484975513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10351_0_0j0
  · exact n10351_0_0j1
  · exact n10351_0_0j2
  · exact n10351_0_0j3
  · exact n10351_0_0j4
  · exact n10351_0_0j5
  · exact n10351_0_0j6
  · exact n10351_0_0j7
  · exact n10351_0_0j8
  · exact n10351_0_0j9
  · exact n10351_0_0j10
private theorem n10352_0_0j0 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t0
private theorem n10352_0_0j1 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t1
private theorem n10352_0_0j2 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t2
private theorem n10352_0_0j3 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t3
private theorem n10352_0_0j5 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t5
private theorem n10352_0_0j6 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10352_0_0v (fun _ => activeSpan137) n10352_0_0t6
private theorem n10352_0_0j7 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t7
private theorem n10352_0_0j8 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t8
private theorem n10352_0_0j9 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10352_0_0v (by simp) n10352_0_0t9
private theorem n10352_0_0j4 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10352_valid endpointValue10353_valid endpointPass10352_4
private theorem n10352_0_0j10 : SpanFeatureComponent (atomOwner ⟨10352,by decide⟩) 137 (⟨484975513,707788800,by decide,by decide⟩ : ℚ) (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10352_valid endpointValue10353_valid endpointPass10352_10
theorem atomReplay10352 : Numerics.SpanFeatureBounds (atomOwner ⟨10352,by decide⟩) (atomSpan ⟨10352,by decide⟩) (atomLeft ⟨10352,by decide⟩) (atomRight ⟨10352,by decide⟩) := by
  have hs : atomSpan ⟨10352,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10352,by decide⟩ = (⟨484975513,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10352,by decide⟩ = (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10352_0_0j0
  · exact n10352_0_0j1
  · exact n10352_0_0j2
  · exact n10352_0_0j3
  · exact n10352_0_0j4
  · exact n10352_0_0j5
  · exact n10352_0_0j6
  · exact n10352_0_0j7
  · exact n10352_0_0j8
  · exact n10352_0_0j9
  · exact n10352_0_0j10
private theorem n10353_0_0j0 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t0
private theorem n10353_0_0j1 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t1
private theorem n10353_0_0j2 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t2
private theorem n10353_0_0j3 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t3
private theorem n10353_0_0j5 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t5
private theorem n10353_0_0j6 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10353_0_0v (fun _ => activeSpan137) n10353_0_0t6
private theorem n10353_0_0j7 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t7
private theorem n10353_0_0j8 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t8
private theorem n10353_0_0j9 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10353_0_0v (by simp) n10353_0_0t9
private theorem n10353_0_0j4 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10353_valid endpointValue10354_valid endpointPass10353_4
private theorem n10353_0_0j10 : SpanFeatureComponent (atomOwner ⟨10353,by decide⟩) 137 (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10353_valid endpointValue10354_valid endpointPass10353_10
theorem atomReplay10353 : Numerics.SpanFeatureBounds (atomOwner ⟨10353,by decide⟩) (atomSpan ⟨10353,by decide⟩) (atomLeft ⟨10353,by decide⟩) (atomRight ⟨10353,by decide⟩) := by
  have hs : atomSpan ⟨10353,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10353,by decide⟩ = (⟨1149578529,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10353,by decide⟩ = (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10353_0_0j0
  · exact n10353_0_0j1
  · exact n10353_0_0j2
  · exact n10353_0_0j3
  · exact n10353_0_0j4
  · exact n10353_0_0j5
  · exact n10353_0_0j6
  · exact n10353_0_0j7
  · exact n10353_0_0j8
  · exact n10353_0_0j9
  · exact n10353_0_0j10
private theorem n10354_0_0j0 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t0
private theorem n10354_0_0j1 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t1
private theorem n10354_0_0j2 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t2
private theorem n10354_0_0j3 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t3
private theorem n10354_0_0j5 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t5
private theorem n10354_0_0j6 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10354_0_0v (fun _ => activeSpan137) n10354_0_0t6
private theorem n10354_0_0j7 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t7
private theorem n10354_0_0j8 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t8
private theorem n10354_0_0j9 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10354_0_0v (by simp) n10354_0_0t9
private theorem n10354_0_0j4 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10354_valid endpointValue10355_valid endpointPass10354_4
private theorem n10354_0_0j10 : SpanFeatureComponent (atomOwner ⟨10354,by decide⟩) 137 (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10354_valid endpointValue10355_valid endpointPass10354_10
theorem atomReplay10354 : Numerics.SpanFeatureBounds (atomOwner ⟨10354,by decide⟩) (atomSpan ⟨10354,by decide⟩) (atomLeft ⟨10354,by decide⟩) (atomRight ⟨10354,by decide⟩) := by
  have hs : atomSpan ⟨10354,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10354,by decide⟩ = (⟨775970237,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10354,by decide⟩ = (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10354_0_0j0
  · exact n10354_0_0j1
  · exact n10354_0_0j2
  · exact n10354_0_0j3
  · exact n10354_0_0j4
  · exact n10354_0_0j5
  · exact n10354_0_0j6
  · exact n10354_0_0j7
  · exact n10354_0_0j8
  · exact n10354_0_0j9
  · exact n10354_0_0j10
private theorem n10355_0_0j0 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t0
private theorem n10355_0_0j1 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t1
private theorem n10355_0_0j2 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t2
private theorem n10355_0_0j3 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t3
private theorem n10355_0_0j5 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t5
private theorem n10355_0_0j6 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10355_0_0v (fun _ => activeSpan137) n10355_0_0t6
private theorem n10355_0_0j7 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t7
private theorem n10355_0_0j8 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t8
private theorem n10355_0_0j9 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10355_0_0v (by simp) n10355_0_0t9
private theorem n10355_0_0j4 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10355_valid endpointValue10356_valid endpointPass10355_4
private theorem n10355_0_0j10 : SpanFeatureComponent (atomOwner ⟨10355,by decide⟩) 137 (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) (⟨35083,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10355_valid endpointValue10356_valid endpointPass10355_10
theorem atomReplay10355 : Numerics.SpanFeatureBounds (atomOwner ⟨10355,by decide⟩) (atomSpan ⟨10355,by decide⟩) (atomLeft ⟨10355,by decide⟩) (atomRight ⟨10355,by decide⟩) := by
  have hs : atomSpan ⟨10355,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10355,by decide⟩ = (⟨31039000417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10355,by decide⟩ = (⟨35083,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10355_0_0j0
  · exact n10355_0_0j1
  · exact n10355_0_0j2
  · exact n10355_0_0j3
  · exact n10355_0_0j4
  · exact n10355_0_0j5
  · exact n10355_0_0j6
  · exact n10355_0_0j7
  · exact n10355_0_0j8
  · exact n10355_0_0j9
  · exact n10355_0_0j10
private theorem n10356_0_0j0 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t0
private theorem n10356_0_0j1 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t1
private theorem n10356_0_0j2 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t2
private theorem n10356_0_0j3 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t3
private theorem n10356_0_0j5 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t5
private theorem n10356_0_0j6 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10356_0_0v (fun _ => activeSpan137) n10356_0_0t6
private theorem n10356_0_0j7 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t7
private theorem n10356_0_0j8 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t8
private theorem n10356_0_0j9 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10356_0_0v (by simp) n10356_0_0t9
private theorem n10356_0_0j4 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10356_valid endpointValue10357_valid endpointPass10356_4
private theorem n10356_0_0j10 : SpanFeatureComponent (atomOwner ⟨10356,by decide⟩) 137 (⟨35083,51200,by decide,by decide⟩ : ℚ) (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10356_valid endpointValue10357_valid endpointPass10356_10
theorem atomReplay10356 : Numerics.SpanFeatureBounds (atomOwner ⟨10356,by decide⟩) (atomSpan ⟨10356,by decide⟩) (atomLeft ⟨10356,by decide⟩) (atomRight ⟨10356,by decide⟩) := by
  have hs : atomSpan ⟨10356,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10356,by decide⟩ = (⟨35083,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10356,by decide⟩ = (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10356_0_0j0
  · exact n10356_0_0j1
  · exact n10356_0_0j2
  · exact n10356_0_0j3
  · exact n10356_0_0j4
  · exact n10356_0_0j5
  · exact n10356_0_0j6
  · exact n10356_0_0j7
  · exact n10356_0_0j8
  · exact n10356_0_0j9
  · exact n10356_0_0j10
private theorem n10357_0_0j0 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t0
private theorem n10357_0_0j1 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t1
private theorem n10357_0_0j2 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t2
private theorem n10357_0_0j3 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t3
private theorem n10357_0_0j5 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t5
private theorem n10357_0_0j6 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10357_0_0v (fun _ => activeSpan137) n10357_0_0t6
private theorem n10357_0_0j7 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t7
private theorem n10357_0_0j8 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t8
private theorem n10357_0_0j9 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10357_0_0v (by simp) n10357_0_0t9
private theorem n10357_0_0j4 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10357_valid endpointValue10358_valid endpointPass10357_4
private theorem n10357_0_0j10 : SpanFeatureComponent (atomOwner ⟨10357,by decide⟩) 137 (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10357_valid endpointValue10358_valid endpointPass10357_10
theorem atomReplay10357 : Numerics.SpanFeatureBounds (atomOwner ⟨10357,by decide⟩) (atomSpan ⟨10357,by decide⟩) (atomLeft ⟨10357,by decide⟩) (atomRight ⟨10357,by decide⟩) := by
  have hs : atomSpan ⟨10357,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10357,by decide⟩ = (⟨31039387487,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10357,by decide⟩ = (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10357_0_0j0
  · exact n10357_0_0j1
  · exact n10357_0_0j2
  · exact n10357_0_0j3
  · exact n10357_0_0j4
  · exact n10357_0_0j5
  · exact n10357_0_0j6
  · exact n10357_0_0j7
  · exact n10357_0_0j8
  · exact n10357_0_0j9
  · exact n10357_0_0j10
private theorem n10358_0_0j0 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t0
private theorem n10358_0_0j1 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t1
private theorem n10358_0_0j2 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t2
private theorem n10358_0_0j3 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t3
private theorem n10358_0_0j5 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t5
private theorem n10358_0_0j6 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10358_0_0v (fun _ => activeSpan137) n10358_0_0t6
private theorem n10358_0_0j7 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t7
private theorem n10358_0_0j8 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t8
private theorem n10358_0_0j9 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10358_0_0v (by simp) n10358_0_0t9
private theorem n10358_0_0j4 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10358_valid endpointValue10359_valid endpointPass10358_4
private theorem n10358_0_0j10 : SpanFeatureComponent (atomOwner ⟨10358,by decide⟩) 137 (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) (⟨229924307,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10358_valid endpointValue10359_valid endpointPass10358_10
theorem atomReplay10358 : Numerics.SpanFeatureBounds (atomOwner ⟨10358,by decide⟩) (atomSpan ⟨10358,by decide⟩) (atomLeft ⟨10358,by decide⟩) (atomRight ⟨10358,by decide⟩) := by
  have hs : atomSpan ⟨10358,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10358,by decide⟩ = (⟨3879947951,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10358,by decide⟩ = (⟨229924307,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10358_0_0j0
  · exact n10358_0_0j1
  · exact n10358_0_0j2
  · exact n10358_0_0j3
  · exact n10358_0_0j4
  · exact n10358_0_0j5
  · exact n10358_0_0j6
  · exact n10358_0_0j7
  · exact n10358_0_0j8
  · exact n10358_0_0j9
  · exact n10358_0_0j10
private theorem n10359_0_0j0 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t0
private theorem n10359_0_0j1 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t1
private theorem n10359_0_0j2 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t2
private theorem n10359_0_0j3 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t3
private theorem n10359_0_0j5 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t5
private theorem n10359_0_0j6 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10359_0_0v (fun _ => activeSpan137) n10359_0_0t6
private theorem n10359_0_0j7 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t7
private theorem n10359_0_0j8 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t8
private theorem n10359_0_0j9 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10359_0_0v (by simp) n10359_0_0t9
private theorem n10359_0_0j4 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10359_valid endpointValue10360_valid endpointPass10359_4
private theorem n10359_0_0j10 : SpanFeatureComponent (atomOwner ⟨10359,by decide⟩) 137 (⟨229924307,335544320,by decide,by decide⟩ : ℚ) (⟨484999703,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10359_valid endpointValue10360_valid endpointPass10359_10
theorem atomReplay10359 : Numerics.SpanFeatureBounds (atomOwner ⟨10359,by decide⟩) (atomSpan ⟨10359,by decide⟩) (atomLeft ⟨10359,by decide⟩) (atomRight ⟨10359,by decide⟩) := by
  have hs : atomSpan ⟨10359,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10359,by decide⟩ = (⟨229924307,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10359,by decide⟩ = (⟨484999703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10359_0_0j0
  · exact n10359_0_0j1
  · exact n10359_0_0j2
  · exact n10359_0_0j3
  · exact n10359_0_0j4
  · exact n10359_0_0j5
  · exact n10359_0_0j6
  · exact n10359_0_0j7
  · exact n10359_0_0j8
  · exact n10359_0_0j9
  · exact n10359_0_0j10
private theorem n10360_0_0j0 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t0
private theorem n10360_0_0j1 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t1
private theorem n10360_0_0j2 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t2
private theorem n10360_0_0j3 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t3
private theorem n10360_0_0j5 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t5
private theorem n10360_0_0j6 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10360_0_0v (fun _ => activeSpan137) n10360_0_0t6
private theorem n10360_0_0j7 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t7
private theorem n10360_0_0j8 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t8
private theorem n10360_0_0j9 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10360_0_0v (by simp) n10360_0_0t9
private theorem n10360_0_0j4 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10360_valid endpointValue10361_valid endpointPass10360_4
private theorem n10360_0_0j10 : SpanFeatureComponent (atomOwner ⟨10360,by decide⟩) 137 (⟨484999703,707788800,by decide,by decide⟩ : ℚ) (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10360_valid endpointValue10361_valid endpointPass10360_10
theorem atomReplay10360 : Numerics.SpanFeatureBounds (atomOwner ⟨10360,by decide⟩) (atomSpan ⟨10360,by decide⟩) (atomLeft ⟨10360,by decide⟩) (atomRight ⟨10360,by decide⟩) := by
  have hs : atomSpan ⟨10360,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10360,by decide⟩ = (⟨484999703,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10360,by decide⟩ = (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10360_0_0j0
  · exact n10360_0_0j1
  · exact n10360_0_0j2
  · exact n10360_0_0j3
  · exact n10360_0_0j4
  · exact n10360_0_0j5
  · exact n10360_0_0j6
  · exact n10360_0_0j7
  · exact n10360_0_0j8
  · exact n10360_0_0j9
  · exact n10360_0_0j10
private theorem n10361_0_0j0 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t0
private theorem n10361_0_0j1 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t1
private theorem n10361_0_0j2 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t2
private theorem n10361_0_0j3 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t3
private theorem n10361_0_0j5 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t5
private theorem n10361_0_0j6 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10361_0_0v (fun _ => activeSpan137) n10361_0_0t6
private theorem n10361_0_0j7 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t7
private theorem n10361_0_0j8 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t8
private theorem n10361_0_0j9 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10361_0_0v (by simp) n10361_0_0t9
private theorem n10361_0_0j4 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10361_valid endpointValue10362_valid endpointPass10361_4
private theorem n10361_0_0j10 : SpanFeatureComponent (atomOwner ⟨10361,by decide⟩) 137 (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) (⟨143705487,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10361_valid endpointValue10362_valid endpointPass10361_10
theorem atomReplay10361 : Numerics.SpanFeatureBounds (atomOwner ⟨10361,by decide⟩) (atomSpan ⟨10361,by decide⟩) (atomLeft ⟨10361,by decide⟩) (atomRight ⟨10361,by decide⟩) := by
  have hs : atomSpan ⟨10361,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10361,by decide⟩ = (⟨31040182243,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10361,by decide⟩ = (⟨143705487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10361_0_0j0
  · exact n10361_0_0j1
  · exact n10361_0_0j2
  · exact n10361_0_0j3
  · exact n10361_0_0j4
  · exact n10361_0_0j5
  · exact n10361_0_0j6
  · exact n10361_0_0j7
  · exact n10361_0_0j8
  · exact n10361_0_0j9
  · exact n10361_0_0j10
private theorem n10362_0_0j0 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t0
private theorem n10362_0_0j1 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t1
private theorem n10362_0_0j2 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t2
private theorem n10362_0_0j3 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t3
private theorem n10362_0_0j5 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t5
private theorem n10362_0_0j6 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10362_0_0v (fun _ => activeSpan137) n10362_0_0t6
private theorem n10362_0_0j7 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t7
private theorem n10362_0_0j8 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t8
private theorem n10362_0_0j9 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10362_0_0v (by simp) n10362_0_0t9
private theorem n10362_0_0j4 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10362_valid endpointValue10363_valid endpointPass10362_4
private theorem n10362_0_0j10 : SpanFeatureComponent (atomOwner ⟨10362,by decide⟩) 137 (⟨143705487,209715200,by decide,by decide⟩ : ℚ) (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10362_valid endpointValue10363_valid endpointPass10362_10
theorem atomReplay10362 : Numerics.SpanFeatureBounds (atomOwner ⟨10362,by decide⟩) (atomSpan ⟨10362,by decide⟩) (atomLeft ⟨10362,by decide⟩) (atomRight ⟨10362,by decide⟩) := by
  have hs : atomSpan ⟨10362,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10362,by decide⟩ = (⟨143705487,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10362,by decide⟩ = (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10362_0_0j0
  · exact n10362_0_0j1
  · exact n10362_0_0j2
  · exact n10362_0_0j3
  · exact n10362_0_0j4
  · exact n10362_0_0j5
  · exact n10362_0_0j6
  · exact n10362_0_0j7
  · exact n10362_0_0j8
  · exact n10362_0_0j9
  · exact n10362_0_0j10
private theorem n10363_0_0j0 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t0
private theorem n10363_0_0j1 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t1
private theorem n10363_0_0j2 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t2
private theorem n10363_0_0j3 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t3
private theorem n10363_0_0j5 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t5
private theorem n10363_0_0j6 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10363_0_0v (fun _ => activeSpan137) n10363_0_0t6
private theorem n10363_0_0j7 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t7
private theorem n10363_0_0j8 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t8
private theorem n10363_0_0j9 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10363_0_0v (by simp) n10363_0_0t9
private theorem n10363_0_0j4 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10363_valid endpointValue10364_valid endpointPass10363_4
private theorem n10363_0_0j10 : SpanFeatureComponent (atomOwner ⟨10363,by decide⟩) 137 (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) (⟨12125311,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10363_valid endpointValue10364_valid endpointPass10363_10
theorem atomReplay10363 : Numerics.SpanFeatureBounds (atomOwner ⟨10363,by decide⟩) (atomSpan ⟨10363,by decide⟩) (atomLeft ⟨10363,by decide⟩) (atomRight ⟨10363,by decide⟩) := by
  have hs : atomSpan ⟨10363,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10363,by decide⟩ = (⟨31040589833,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10363,by decide⟩ = (⟨12125311,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10363_0_0j0
  · exact n10363_0_0j1
  · exact n10363_0_0j2
  · exact n10363_0_0j3
  · exact n10363_0_0j4
  · exact n10363_0_0j5
  · exact n10363_0_0j6
  · exact n10363_0_0j7
  · exact n10363_0_0j8
  · exact n10363_0_0j9
  · exact n10363_0_0j10
private theorem n10364_0_0j0 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t0
private theorem n10364_0_0j1 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t1
private theorem n10364_0_0j2 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t2
private theorem n10364_0_0j3 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t3
private theorem n10364_0_0j5 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t5
private theorem n10364_0_0j6 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10364_0_0v (fun _ => activeSpan137) n10364_0_0t6
private theorem n10364_0_0j7 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t7
private theorem n10364_0_0j8 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t8
private theorem n10364_0_0j9 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10364_0_0v (by simp) n10364_0_0t9
private theorem n10364_0_0j4 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10364_valid endpointValue10365_valid endpointPass10364_4
private theorem n10364_0_0j10 : SpanFeatureComponent (atomOwner ⟨10364,by decide⟩) 137 (⟨12125311,17694720,by decide,by decide⟩ : ℚ) (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10364_valid endpointValue10365_valid endpointPass10364_10
theorem atomReplay10364 : Numerics.SpanFeatureBounds (atomOwner ⟨10364,by decide⟩) (atomSpan ⟨10364,by decide⟩) (atomLeft ⟨10364,by decide⟩) (atomRight ⟨10364,by decide⟩) := by
  have hs : atomSpan ⟨10364,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10364,by decide⟩ = (⟨12125311,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10364,by decide⟩ = (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10364_0_0j0
  · exact n10364_0_0j1
  · exact n10364_0_0j2
  · exact n10364_0_0j3
  · exact n10364_0_0j4
  · exact n10364_0_0j5
  · exact n10364_0_0j6
  · exact n10364_0_0j7
  · exact n10364_0_0j8
  · exact n10364_0_0j9
  · exact n10364_0_0j10
private theorem n10365_0_0j0 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t0
private theorem n10365_0_0j1 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t1
private theorem n10365_0_0j2 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t2
private theorem n10365_0_0j3 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t3
private theorem n10365_0_0j5 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t5
private theorem n10365_0_0j6 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10365_0_0v (fun _ => activeSpan137) n10365_0_0t6
private theorem n10365_0_0j7 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t7
private theorem n10365_0_0j8 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t8
private theorem n10365_0_0j9 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10365_0_0v (by simp) n10365_0_0t9
private theorem n10365_0_0j4 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10365_valid endpointValue10366_valid endpointPass10365_4
private theorem n10365_0_0j10 : SpanFeatureComponent (atomOwner ⟨10365,by decide⟩) 137 (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10365_valid endpointValue10366_valid endpointPass10365_10
theorem atomReplay10365 : Numerics.SpanFeatureBounds (atomOwner ⟨10365,by decide⟩) (atomSpan ⟨10365,by decide⟩) (atomLeft ⟨10365,by decide⟩) (atomRight ⟨10365,by decide⟩) := by
  have hs : atomSpan ⟨10365,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10365,by decide⟩ = (⟨1149666821,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10365,by decide⟩ = (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10365_0_0j0
  · exact n10365_0_0j1
  · exact n10365_0_0j2
  · exact n10365_0_0j3
  · exact n10365_0_0j4
  · exact n10365_0_0j5
  · exact n10365_0_0j6
  · exact n10365_0_0j7
  · exact n10365_0_0j8
  · exact n10365_0_0j9
  · exact n10365_0_0j10
private theorem n10366_0_0j0 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t0
private theorem n10366_0_0j1 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t1
private theorem n10366_0_0j2 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t2
private theorem n10366_0_0j3 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t3
private theorem n10366_0_0j5 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t5
private theorem n10366_0_0j6 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10366_0_0v (fun _ => activeSpan137) n10366_0_0t6
private theorem n10366_0_0j7 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t7
private theorem n10366_0_0j8 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t8
private theorem n10366_0_0j9 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10366_0_0v (by simp) n10366_0_0t9
private theorem n10366_0_0j4 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10366_valid endpointValue10367_valid endpointPass10366_4
private theorem n10366_0_0j10 : SpanFeatureComponent (atomOwner ⟨10366,by decide⟩) 137 (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10366_valid endpointValue10367_valid endpointPass10366_10
theorem atomReplay10366 : Numerics.SpanFeatureBounds (atomOwner ⟨10366,by decide⟩) (atomSpan ⟨10366,by decide⟩) (atomLeft ⟨10366,by decide⟩) (atomRight ⟨10366,by decide⟩) := by
  have hs : atomSpan ⟨10366,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10366,by decide⟩ = (⟨3880151731,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10366,by decide⟩ = (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10366_0_0j0
  · exact n10366_0_0j1
  · exact n10366_0_0j2
  · exact n10366_0_0j3
  · exact n10366_0_0j4
  · exact n10366_0_0j5
  · exact n10366_0_0j6
  · exact n10366_0_0j7
  · exact n10366_0_0j8
  · exact n10366_0_0j9
  · exact n10366_0_0j10
private theorem n10367_0_0j0 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t0
private theorem n10367_0_0j1 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t1
private theorem n10367_0_0j2 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t2
private theorem n10367_0_0j3 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t3
private theorem n10367_0_0j5 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t5
private theorem n10367_0_0j6 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10367_0_0v (fun _ => activeSpan137) n10367_0_0t6
private theorem n10367_0_0j7 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t7
private theorem n10367_0_0j8 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t8
private theorem n10367_0_0j9 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10367_0_0v (by simp) n10367_0_0t9
private theorem n10367_0_0j4 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10367_valid endpointValue10368_valid endpointPass10367_4
private theorem n10367_0_0j10 : SpanFeatureComponent (atomOwner ⟨10367,by decide⟩) 137 (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) (⟨17963911,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10367_valid endpointValue10368_valid endpointPass10367_10
theorem atomReplay10367 : Numerics.SpanFeatureBounds (atomOwner ⟨10367,by decide⟩) (atomSpan ⟨10367,by decide⟩) (atomLeft ⟨10367,by decide⟩) (atomRight ⟨10367,by decide⟩) := by
  have hs : atomSpan ⟨10367,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10367,by decide⟩ = (⟨31041425197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10367,by decide⟩ = (⟨17963911,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10367_0_0j0
  · exact n10367_0_0j1
  · exact n10367_0_0j2
  · exact n10367_0_0j3
  · exact n10367_0_0j4
  · exact n10367_0_0j5
  · exact n10367_0_0j6
  · exact n10367_0_0j7
  · exact n10367_0_0j8
  · exact n10367_0_0j9
  · exact n10367_0_0j10

theorem replayPart323 : CoversIndices AtomReplayed 10336 10368 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10336 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10336
  · intro h
    exact atomReplay10337
  · intro h
    exact atomReplay10338
  · intro h
    exact atomReplay10339
  · intro h
    exact atomReplay10340
  · intro h
    exact atomReplay10341
  · intro h
    exact atomReplay10342
  · intro h
    exact atomReplay10343
  · intro h
    exact atomReplay10344
  · intro h
    exact atomReplay10345
  · intro h
    exact atomReplay10346
  · intro h
    exact atomReplay10347
  · intro h
    exact atomReplay10348
  · intro h
    exact atomReplay10349
  · intro h
    exact atomReplay10350
  · intro h
    exact atomReplay10351
  · intro h
    exact atomReplay10352
  · intro h
    exact atomReplay10353
  · intro h
    exact atomReplay10354
  · intro h
    exact atomReplay10355
  · intro h
    exact atomReplay10356
  · intro h
    exact atomReplay10357
  · intro h
    exact atomReplay10358
  · intro h
    exact atomReplay10359
  · intro h
    exact atomReplay10360
  · intro h
    exact atomReplay10361
  · intro h
    exact atomReplay10362
  · intro h
    exact atomReplay10363
  · intro h
    exact atomReplay10364
  · intro h
    exact atomReplay10365
  · intro h
    exact atomReplay10366
  · intro h
    exact atomReplay10367
end Frankl.CertificateFeature
