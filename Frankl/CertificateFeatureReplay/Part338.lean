import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part338
import Frankl.CertificateFeatureReplay.Part336
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part018
import Frankl.CertificateDerivativeRegions.Part049
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n10816_0_0j0 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t0
private theorem n10816_0_0j1 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t1
private theorem n10816_0_0j2 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t2
private theorem n10816_0_0j3 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t3
private theorem n10816_0_0j5 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t5
private theorem n10816_0_0j6 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10816_0_0v (fun _ => activeSpan137) n10816_0_0t6
private theorem n10816_0_0j7 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t7
private theorem n10816_0_0j8 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t8
private theorem n10816_0_0j9 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10816_0_0v (by simp) n10816_0_0t9
private theorem n10816_0_0j4 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10816_valid endpointValue10817_valid endpointPass10816_4
private theorem n10816_0_0j10 : SpanFeatureComponent (atomOwner ⟨10816,by decide⟩) 137 (⟨7629173,11059200,by decide,by decide⟩ : ℚ) (⟨488277163,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10816_valid endpointValue10817_valid endpointPass10816_10
theorem atomReplay10816 : Numerics.SpanFeatureBounds (atomOwner ⟨10816,by decide⟩) (atomSpan ⟨10816,by decide⟩) (atomLeft ⟨10816,by decide⟩) (atomRight ⟨10816,by decide⟩) := by
  have hs : atomSpan ⟨10816,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10816,by decide⟩ = (⟨7629173,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10816,by decide⟩ = (⟨488277163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10816_0_0j0
  · exact n10816_0_0j1
  · exact n10816_0_0j2
  · exact n10816_0_0j3
  · exact n10816_0_0j4
  · exact n10816_0_0j5
  · exact n10816_0_0j6
  · exact n10816_0_0j7
  · exact n10816_0_0j8
  · exact n10816_0_0j9
  · exact n10816_0_0j10
private theorem n10817_0_0j0 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t0
private theorem n10817_0_0j1 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t1
private theorem n10817_0_0j2 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t2
private theorem n10817_0_0j3 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t3
private theorem n10817_0_0j5 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t5
private theorem n10817_0_0j6 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10817_0_0v (fun _ => activeSpan137) n10817_0_0t6
private theorem n10817_0_0j7 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t7
private theorem n10817_0_0j8 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t8
private theorem n10817_0_0j9 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10817_0_0v (by simp) n10817_0_0t9
private theorem n10817_0_0j4 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10817_valid endpointValue10818_valid endpointPass10817_4
private theorem n10817_0_0j10 : SpanFeatureComponent (atomOwner ⟨10817,by decide⟩) 137 (⟨488277163,707788800,by decide,by decide⟩ : ℚ) (⟨2260587,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10817_valid endpointValue10818_valid endpointPass10817_10
theorem atomReplay10817 : Numerics.SpanFeatureBounds (atomOwner ⟨10817,by decide⟩) (atomSpan ⟨10817,by decide⟩) (atomLeft ⟨10817,by decide⟩) (atomRight ⟨10817,by decide⟩) := by
  have hs : atomSpan ⟨10817,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10817,by decide⟩ = (⟨488277163,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10817,by decide⟩ = (⟨2260587,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10817_0_0j0
  · exact n10817_0_0j1
  · exact n10817_0_0j2
  · exact n10817_0_0j3
  · exact n10817_0_0j4
  · exact n10817_0_0j5
  · exact n10817_0_0j6
  · exact n10817_0_0j7
  · exact n10817_0_0j8
  · exact n10817_0_0j9
  · exact n10817_0_0j10
private theorem n10818_0_0j0 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t0
private theorem n10818_0_0j1 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t1
private theorem n10818_0_0j2 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t2
private theorem n10818_0_0j3 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t3
private theorem n10818_0_0j5 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t5
private theorem n10818_0_0j6 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10818_0_0v (fun _ => activeSpan137) n10818_0_0t6
private theorem n10818_0_0j7 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t7
private theorem n10818_0_0j8 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t8
private theorem n10818_0_0j9 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10818_0_0v (by simp) n10818_0_0t9
private theorem n10818_0_0j4 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10818_valid endpointValue10819_valid endpointPass10818_4
private theorem n10818_0_0j10 : SpanFeatureComponent (atomOwner ⟨10818,by decide⟩) 137 (⟨2260587,3276800,by decide,by decide⟩ : ℚ) (⟨488295953,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10818_valid endpointValue10819_valid endpointPass10818_10
theorem atomReplay10818 : Numerics.SpanFeatureBounds (atomOwner ⟨10818,by decide⟩) (atomSpan ⟨10818,by decide⟩) (atomLeft ⟨10818,by decide⟩) (atomRight ⟨10818,by decide⟩) := by
  have hs : atomSpan ⟨10818,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10818,by decide⟩ = (⟨2260587,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10818,by decide⟩ = (⟨488295953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10818_0_0j0
  · exact n10818_0_0j1
  · exact n10818_0_0j2
  · exact n10818_0_0j3
  · exact n10818_0_0j4
  · exact n10818_0_0j5
  · exact n10818_0_0j6
  · exact n10818_0_0j7
  · exact n10818_0_0j8
  · exact n10818_0_0j9
  · exact n10818_0_0j10
private theorem n10819_0_0j0 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t0
private theorem n10819_0_0j1 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t1
private theorem n10819_0_0j2 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t2
private theorem n10819_0_0j3 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t3
private theorem n10819_0_0j5 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t5
private theorem n10819_0_0j6 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10819_0_0v (fun _ => activeSpan137) n10819_0_0t6
private theorem n10819_0_0j7 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t7
private theorem n10819_0_0j8 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t8
private theorem n10819_0_0j9 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10819_0_0v (by simp) n10819_0_0t9
private theorem n10819_0_0j4 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10819_valid endpointValue10820_valid endpointPass10819_4
private theorem n10819_0_0j10 : SpanFeatureComponent (atomOwner ⟨10819,by decide⟩) 137 (⟨488295953,707788800,by decide,by decide⟩ : ℚ) (⟨23843,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10819_valid endpointValue10820_valid endpointPass10819_10
theorem atomReplay10819 : Numerics.SpanFeatureBounds (atomOwner ⟨10819,by decide⟩) (atomSpan ⟨10819,by decide⟩) (atomLeft ⟨10819,by decide⟩) (atomRight ⟨10819,by decide⟩) := by
  have hs : atomSpan ⟨10819,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10819,by decide⟩ = (⟨488295953,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10819,by decide⟩ = (⟨23843,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10819_0_0j0
  · exact n10819_0_0j1
  · exact n10819_0_0j2
  · exact n10819_0_0j3
  · exact n10819_0_0j4
  · exact n10819_0_0j5
  · exact n10819_0_0j6
  · exact n10819_0_0j7
  · exact n10819_0_0j8
  · exact n10819_0_0j9
  · exact n10819_0_0j10
private theorem n10820_0_0j0 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t0
private theorem n10820_0_0j1 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t1
private theorem n10820_0_0j2 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t2
private theorem n10820_0_0j3 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t3
private theorem n10820_0_0j5 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t5
private theorem n10820_0_0j6 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10820_0_0v (fun _ => activeSpan137) n10820_0_0t6
private theorem n10820_0_0j7 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t7
private theorem n10820_0_0j8 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t8
private theorem n10820_0_0j9 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10820_0_0v (by simp) n10820_0_0t9
private theorem n10820_0_0j4 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10820_valid endpointValue10821_valid endpointPass10820_4
private theorem n10820_0_0j10 : SpanFeatureComponent (atomOwner ⟨10820,by decide⟩) 137 (⟨23843,34560,by decide,by decide⟩ : ℚ) (⟨18085661,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10820_valid endpointValue10821_valid endpointPass10820_10
theorem atomReplay10820 : Numerics.SpanFeatureBounds (atomOwner ⟨10820,by decide⟩) (atomSpan ⟨10820,by decide⟩) (atomLeft ⟨10820,by decide⟩) (atomRight ⟨10820,by decide⟩) := by
  have hs : atomSpan ⟨10820,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10820,by decide⟩ = (⟨23843,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10820,by decide⟩ = (⟨18085661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10820_0_0j0
  · exact n10820_0_0j1
  · exact n10820_0_0j2
  · exact n10820_0_0j3
  · exact n10820_0_0j4
  · exact n10820_0_0j5
  · exact n10820_0_0j6
  · exact n10820_0_0j7
  · exact n10820_0_0j8
  · exact n10820_0_0j9
  · exact n10820_0_0j10
private theorem n10821_0_0j0 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t0
private theorem n10821_0_0j1 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t1
private theorem n10821_0_0j2 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t2
private theorem n10821_0_0j3 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t3
private theorem n10821_0_0j5 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t5
private theorem n10821_0_0j6 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10821_0_0v (fun _ => activeSpan137) n10821_0_0t6
private theorem n10821_0_0j7 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t7
private theorem n10821_0_0j8 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t8
private theorem n10821_0_0j9 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10821_0_0v (by simp) n10821_0_0t9
private theorem n10821_0_0j4 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10821_valid endpointValue10822_valid endpointPass10821_4
private theorem n10821_0_0j10 : SpanFeatureComponent (atomOwner ⟨10821,by decide⟩) 137 (⟨18085661,26214400,by decide,by decide⟩ : ℚ) (⟨61040071,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10821_valid endpointValue10822_valid endpointPass10821_10
theorem atomReplay10821 : Numerics.SpanFeatureBounds (atomOwner ⟨10821,by decide⟩) (atomSpan ⟨10821,by decide⟩) (atomLeft ⟨10821,by decide⟩) (atomRight ⟨10821,by decide⟩) := by
  have hs : atomSpan ⟨10821,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10821,by decide⟩ = (⟨18085661,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10821,by decide⟩ = (⟨61040071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10821_0_0j0
  · exact n10821_0_0j1
  · exact n10821_0_0j2
  · exact n10821_0_0j3
  · exact n10821_0_0j4
  · exact n10821_0_0j5
  · exact n10821_0_0j6
  · exact n10821_0_0j7
  · exact n10821_0_0j8
  · exact n10821_0_0j9
  · exact n10821_0_0j10
private theorem n10822_0_0j0 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t0
private theorem n10822_0_0j1 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t1
private theorem n10822_0_0j2 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t2
private theorem n10822_0_0j3 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t3
private theorem n10822_0_0j5 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t5
private theorem n10822_0_0j6 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10822_0_0v (fun _ => activeSpan137) n10822_0_0t6
private theorem n10822_0_0j7 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t7
private theorem n10822_0_0j8 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t8
private theorem n10822_0_0j9 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10822_0_0v (by simp) n10822_0_0t9
private theorem n10822_0_0j4 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10822_valid endpointValue10823_valid endpointPass10822_4
private theorem n10822_0_0j10 : SpanFeatureComponent (atomOwner ⟨10822,by decide⟩) 137 (⟨61040071,88473600,by decide,by decide⟩ : ℚ) (⟨488327797,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10822_valid endpointValue10823_valid endpointPass10822_10
theorem atomReplay10822 : Numerics.SpanFeatureBounds (atomOwner ⟨10822,by decide⟩) (atomSpan ⟨10822,by decide⟩) (atomLeft ⟨10822,by decide⟩) (atomRight ⟨10822,by decide⟩) := by
  have hs : atomSpan ⟨10822,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10822,by decide⟩ = (⟨61040071,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10822,by decide⟩ = (⟨488327797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10822_0_0j0
  · exact n10822_0_0j1
  · exact n10822_0_0j2
  · exact n10822_0_0j3
  · exact n10822_0_0j4
  · exact n10822_0_0j5
  · exact n10822_0_0j6
  · exact n10822_0_0j7
  · exact n10822_0_0j8
  · exact n10822_0_0j9
  · exact n10822_0_0j10
private theorem n10823_0_0j0 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t0
private theorem n10823_0_0j1 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t1
private theorem n10823_0_0j2 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t2
private theorem n10823_0_0j3 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t3
private theorem n10823_0_0j5 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t5
private theorem n10823_0_0j6 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10823_0_0v (fun _ => activeSpan137) n10823_0_0t6
private theorem n10823_0_0j7 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t7
private theorem n10823_0_0j8 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t8
private theorem n10823_0_0j9 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10823_0_0v (by simp) n10823_0_0t9
private theorem n10823_0_0j4 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10823_valid endpointValue10824_valid endpointPass10823_4
private theorem n10823_0_0j10 : SpanFeatureComponent (atomOwner ⟨10823,by decide⟩) 137 (⟨488327797,707788800,by decide,by decide⟩ : ℚ) (⟨282601,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10823_valid endpointValue10824_valid endpointPass10823_10
theorem atomReplay10823 : Numerics.SpanFeatureBounds (atomOwner ⟨10823,by decide⟩) (atomSpan ⟨10823,by decide⟩) (atomLeft ⟨10823,by decide⟩) (atomRight ⟨10823,by decide⟩) := by
  have hs : atomSpan ⟨10823,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10823,by decide⟩ = (⟨488327797,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10823,by decide⟩ = (⟨282601,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10823_0_0j0
  · exact n10823_0_0j1
  · exact n10823_0_0j2
  · exact n10823_0_0j3
  · exact n10823_0_0j4
  · exact n10823_0_0j5
  · exact n10823_0_0j6
  · exact n10823_0_0j7
  · exact n10823_0_0j8
  · exact n10823_0_0j9
  · exact n10823_0_0j10
private theorem n10824_0_0j0 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t0
private theorem n10824_0_0j1 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t1
private theorem n10824_0_0j2 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t2
private theorem n10824_0_0j3 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t3
private theorem n10824_0_0j5 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t5
private theorem n10824_0_0j6 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10824_0_0v (fun _ => activeSpan137) n10824_0_0t6
private theorem n10824_0_0j7 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t7
private theorem n10824_0_0j8 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t8
private theorem n10824_0_0j9 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10824_0_0v (by simp) n10824_0_0t9
private theorem n10824_0_0j4 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10824_valid endpointValue10825_valid endpointPass10824_4
private theorem n10824_0_0j10 : SpanFeatureComponent (atomOwner ⟨10824,by decide⟩) 137 (⟨282601,409600,by decide,by decide⟩ : ℚ) (⟨97668151,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10824_valid endpointValue10825_valid endpointPass10824_10
theorem atomReplay10824 : Numerics.SpanFeatureBounds (atomOwner ⟨10824,by decide⟩) (atomSpan ⟨10824,by decide⟩) (atomLeft ⟨10824,by decide⟩) (atomRight ⟨10824,by decide⟩) := by
  have hs : atomSpan ⟨10824,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10824,by decide⟩ = (⟨282601,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10824,by decide⟩ = (⟨97668151,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10824_0_0j0
  · exact n10824_0_0j1
  · exact n10824_0_0j2
  · exact n10824_0_0j3
  · exact n10824_0_0j4
  · exact n10824_0_0j5
  · exact n10824_0_0j6
  · exact n10824_0_0j7
  · exact n10824_0_0j8
  · exact n10824_0_0j9
  · exact n10824_0_0j10
private theorem n10825_0_0j0 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t0
private theorem n10825_0_0j1 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t1
private theorem n10825_0_0j2 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t2
private theorem n10825_0_0j3 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t3
private theorem n10825_0_0j5 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t5
private theorem n10825_0_0j6 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10825_0_0v (fun _ => activeSpan137) n10825_0_0t6
private theorem n10825_0_0j7 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t7
private theorem n10825_0_0j8 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t8
private theorem n10825_0_0j9 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10825_0_0v (by simp) n10825_0_0t9
private theorem n10825_0_0j4 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10825_valid endpointValue10826_valid endpointPass10825_4
private theorem n10825_0_0j10 : SpanFeatureComponent (atomOwner ⟨10825,by decide⟩) 137 (⟨97668151,141557760,by decide,by decide⟩ : ℚ) (⟨61043309,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10825_valid endpointValue10826_valid endpointPass10825_10
theorem atomReplay10825 : Numerics.SpanFeatureBounds (atomOwner ⟨10825,by decide⟩) (atomSpan ⟨10825,by decide⟩) (atomLeft ⟨10825,by decide⟩) (atomRight ⟨10825,by decide⟩) := by
  have hs : atomSpan ⟨10825,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10825,by decide⟩ = (⟨97668151,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10825,by decide⟩ = (⟨61043309,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10825_0_0j0
  · exact n10825_0_0j1
  · exact n10825_0_0j2
  · exact n10825_0_0j3
  · exact n10825_0_0j4
  · exact n10825_0_0j5
  · exact n10825_0_0j6
  · exact n10825_0_0j7
  · exact n10825_0_0j8
  · exact n10825_0_0j9
  · exact n10825_0_0j10
private theorem n10826_0_0j0 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t0
private theorem n10826_0_0j1 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t1
private theorem n10826_0_0j2 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t2
private theorem n10826_0_0j3 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t3
private theorem n10826_0_0j5 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t5
private theorem n10826_0_0j6 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10826_0_0v (fun _ => activeSpan137) n10826_0_0t6
private theorem n10826_0_0j7 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t7
private theorem n10826_0_0j8 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t8
private theorem n10826_0_0j9 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10826_0_0v (by simp) n10826_0_0t9
private theorem n10826_0_0j4 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10826_valid endpointValue10827_valid endpointPass10826_4
private theorem n10826_0_0j10 : SpanFeatureComponent (atomOwner ⟨10826,by decide⟩) 137 (⟨61043309,88473600,by decide,by decide⟩ : ℚ) (⟨953821,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10826_valid endpointValue10827_valid endpointPass10826_10
theorem atomReplay10826 : Numerics.SpanFeatureBounds (atomOwner ⟨10826,by decide⟩) (atomSpan ⟨10826,by decide⟩) (atomLeft ⟨10826,by decide⟩) (atomRight ⟨10826,by decide⟩) := by
  have hs : atomSpan ⟨10826,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10826,by decide⟩ = (⟨61043309,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10826,by decide⟩ = (⟨953821,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10826_0_0j0
  · exact n10826_0_0j1
  · exact n10826_0_0j2
  · exact n10826_0_0j3
  · exact n10826_0_0j4
  · exact n10826_0_0j5
  · exact n10826_0_0j6
  · exact n10826_0_0j7
  · exact n10826_0_0j8
  · exact n10826_0_0j9
  · exact n10826_0_0j10
private theorem n10827_0_0j0 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t0
private theorem n10827_0_0j1 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t1
private theorem n10827_0_0j2 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t2
private theorem n10827_0_0j3 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t3
private theorem n10827_0_0j5 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t5
private theorem n10827_0_0j6 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10827_0_0v (fun _ => activeSpan137) n10827_0_0t6
private theorem n10827_0_0j7 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t7
private theorem n10827_0_0j8 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t8
private theorem n10827_0_0j9 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10827_0_0v (by simp) n10827_0_0t9
private theorem n10827_0_0j4 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10827_valid endpointValue10828_valid endpointPass10827_4
private theorem n10827_0_0j10 : SpanFeatureComponent (atomOwner ⟨10827,by decide⟩) 137 (⟨953821,1382400,by decide,by decide⟩ : ℚ) (⟨452189,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10827_valid endpointValue10828_valid endpointPass10827_10
theorem atomReplay10827 : Numerics.SpanFeatureBounds (atomOwner ⟨10827,by decide⟩) (atomSpan ⟨10827,by decide⟩) (atomLeft ⟨10827,by decide⟩) (atomRight ⟨10827,by decide⟩) := by
  have hs : atomSpan ⟨10827,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10827,by decide⟩ = (⟨953821,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10827,by decide⟩ = (⟨452189,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10827_0_0j0
  · exact n10827_0_0j1
  · exact n10827_0_0j2
  · exact n10827_0_0j3
  · exact n10827_0_0j4
  · exact n10827_0_0j5
  · exact n10827_0_0j6
  · exact n10827_0_0j7
  · exact n10827_0_0j8
  · exact n10827_0_0j9
  · exact n10827_0_0j10
private theorem n10828_0_0j0 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t0
private theorem n10828_0_0j1 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t1
private theorem n10828_0_0j2 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t2
private theorem n10828_0_0j3 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t3
private theorem n10828_0_0j5 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t5
private theorem n10828_0_0j6 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10828_0_0v (fun _ => activeSpan137) n10828_0_0t6
private theorem n10828_0_0j7 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t7
private theorem n10828_0_0j8 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t8
private theorem n10828_0_0j9 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10828_0_0v (by simp) n10828_0_0t9
private theorem n10828_0_0j4 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10828_valid endpointValue10829_valid endpointPass10828_4
private theorem n10828_0_0j10 : SpanFeatureComponent (atomOwner ⟨10828,by decide⟩) 137 (⟨452189,655360,by decide,by decide⟩ : ℚ) (⟨7630777,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10828_valid endpointValue10829_valid endpointPass10828_10
theorem atomReplay10828 : Numerics.SpanFeatureBounds (atomOwner ⟨10828,by decide⟩) (atomSpan ⟨10828,by decide⟩) (atomLeft ⟨10828,by decide⟩) (atomRight ⟨10828,by decide⟩) := by
  have hs : atomSpan ⟨10828,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10828,by decide⟩ = (⟨452189,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10828,by decide⟩ = (⟨7630777,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10828_0_0j0
  · exact n10828_0_0j1
  · exact n10828_0_0j2
  · exact n10828_0_0j3
  · exact n10828_0_0j4
  · exact n10828_0_0j5
  · exact n10828_0_0j6
  · exact n10828_0_0j7
  · exact n10828_0_0j8
  · exact n10828_0_0j9
  · exact n10828_0_0j10
private theorem n10829_0_0j0 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t0
private theorem n10829_0_0j1 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t1
private theorem n10829_0_0j2 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t2
private theorem n10829_0_0j3 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t3
private theorem n10829_0_0j5 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t5
private theorem n10829_0_0j6 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes137) n10829_0_0v (fun _ => activeSpan137) n10829_0_0t6
private theorem n10829_0_0j7 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t7
private theorem n10829_0_0j8 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t8
private theorem n10829_0_0j9 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10829_0_0v (by simp) n10829_0_0t9
private theorem n10829_0_0j4 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion144.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10829_valid endpointValue10830_valid endpointPass10829_4
private theorem n10829_0_0j10 : SpanFeatureComponent (atomOwner ⟨10829,by decide⟩) 137 (⟨7630777,11059200,by decide,by decide⟩ : ℚ) (⟨69,100,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion392.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10829_valid endpointValue10830_valid endpointPass10829_10
theorem atomReplay10829 : Numerics.SpanFeatureBounds (atomOwner ⟨10829,by decide⟩) (atomSpan ⟨10829,by decide⟩) (atomLeft ⟨10829,by decide⟩) (atomRight ⟨10829,by decide⟩) := by
  have hs : atomSpan ⟨10829,by decide⟩ = 137 := by decide +kernel
  have hl : atomLeft ⟨10829,by decide⟩ = (⟨7630777,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10829,by decide⟩ = (⟨69,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10829_0_0j0
  · exact n10829_0_0j1
  · exact n10829_0_0j2
  · exact n10829_0_0j3
  · exact n10829_0_0j4
  · exact n10829_0_0j5
  · exact n10829_0_0j6
  · exact n10829_0_0j7
  · exact n10829_0_0j8
  · exact n10829_0_0j9
  · exact n10829_0_0j10
private theorem n10830_0_0j0 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t0
private theorem n10830_0_0j1 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t1
private theorem n10830_0_0j2 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t2
private theorem n10830_0_0j3 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t3
private theorem n10830_0_0j5 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t5
private theorem n10830_0_0j6 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10830_0_0v (fun _ => activeSpan138) n10830_0_0t6
private theorem n10830_0_0j7 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t7
private theorem n10830_0_0j8 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t8
private theorem n10830_0_0j9 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10830_0_0v (by simp) n10830_0_0t9
private theorem n10830_0_0j4 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10830_valid endpointValue10831_valid endpointPass10830_4
private theorem n10830_0_0j10 : SpanFeatureComponent (atomOwner ⟨10830,by decide⟩) 138 (⟨69,100,by decide,by decide⟩ : ℚ) (⟨7630919,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10830_valid endpointValue10831_valid endpointPass10830_10
theorem atomReplay10830 : Numerics.SpanFeatureBounds (atomOwner ⟨10830,by decide⟩) (atomSpan ⟨10830,by decide⟩) (atomLeft ⟨10830,by decide⟩) (atomRight ⟨10830,by decide⟩) := by
  have hs : atomSpan ⟨10830,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10830,by decide⟩ = (⟨69,100,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10830,by decide⟩ = (⟨7630919,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10830_0_0j0
  · exact n10830_0_0j1
  · exact n10830_0_0j2
  · exact n10830_0_0j3
  · exact n10830_0_0j4
  · exact n10830_0_0j5
  · exact n10830_0_0j6
  · exact n10830_0_0j7
  · exact n10830_0_0j8
  · exact n10830_0_0j9
  · exact n10830_0_0j10
private theorem n10831_0_0j0 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t0
private theorem n10831_0_0j1 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t1
private theorem n10831_0_0j2 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t2
private theorem n10831_0_0j3 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t3
private theorem n10831_0_0j5 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t5
private theorem n10831_0_0j6 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10831_0_0v (fun _ => activeSpan138) n10831_0_0t6
private theorem n10831_0_0j7 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t7
private theorem n10831_0_0j8 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t8
private theorem n10831_0_0j9 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10831_0_0v (by simp) n10831_0_0t9
private theorem n10831_0_0j4 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10831_valid endpointValue10832_valid endpointPass10831_4
private theorem n10831_0_0j10 : SpanFeatureComponent (atomOwner ⟨10831,by decide⟩) 138 (⟨7630919,11059200,by decide,by decide⟩ : ℚ) (⟨2261039,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10831_valid endpointValue10832_valid endpointPass10831_10
theorem atomReplay10831 : Numerics.SpanFeatureBounds (atomOwner ⟨10831,by decide⟩) (atomSpan ⟨10831,by decide⟩) (atomLeft ⟨10831,by decide⟩) (atomRight ⟨10831,by decide⟩) := by
  have hs : atomSpan ⟨10831,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10831,by decide⟩ = (⟨7630919,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10831,by decide⟩ = (⟨2261039,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10831_0_0j0
  · exact n10831_0_0j1
  · exact n10831_0_0j2
  · exact n10831_0_0j3
  · exact n10831_0_0j4
  · exact n10831_0_0j5
  · exact n10831_0_0j6
  · exact n10831_0_0j7
  · exact n10831_0_0j8
  · exact n10831_0_0j9
  · exact n10831_0_0j10
private theorem n10832_0_0j0 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t0
private theorem n10832_0_0j1 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t1
private theorem n10832_0_0j2 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t2
private theorem n10832_0_0j3 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t3
private theorem n10832_0_0j5 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t5
private theorem n10832_0_0j6 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10832_0_0v (fun _ => activeSpan138) n10832_0_0t6
private theorem n10832_0_0j7 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t7
private theorem n10832_0_0j8 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t8
private theorem n10832_0_0j9 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10832_0_0v (by simp) n10832_0_0t9
private theorem n10832_0_0j4 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10832_valid endpointValue10833_valid endpointPass10832_4
private theorem n10832_0_0j10 : SpanFeatureComponent (atomOwner ⟨10832,by decide⟩) 138 (⟨2261039,3276800,by decide,by decide⟩ : ℚ) (⟨953891,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10832_valid endpointValue10833_valid endpointPass10832_10
theorem atomReplay10832 : Numerics.SpanFeatureBounds (atomOwner ⟨10832,by decide⟩) (atomSpan ⟨10832,by decide⟩) (atomLeft ⟨10832,by decide⟩) (atomRight ⟨10832,by decide⟩) := by
  have hs : atomSpan ⟨10832,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10832,by decide⟩ = (⟨2261039,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10832,by decide⟩ = (⟨953891,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10832_0_0j0
  · exact n10832_0_0j1
  · exact n10832_0_0j2
  · exact n10832_0_0j3
  · exact n10832_0_0j4
  · exact n10832_0_0j5
  · exact n10832_0_0j6
  · exact n10832_0_0j7
  · exact n10832_0_0j8
  · exact n10832_0_0j9
  · exact n10832_0_0j10
private theorem n10833_0_0j0 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t0
private theorem n10833_0_0j1 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t1
private theorem n10833_0_0j2 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t2
private theorem n10833_0_0j3 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t3
private theorem n10833_0_0j5 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t5
private theorem n10833_0_0j6 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10833_0_0v (fun _ => activeSpan138) n10833_0_0t6
private theorem n10833_0_0j7 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t7
private theorem n10833_0_0j8 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t8
private theorem n10833_0_0j9 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10833_0_0v (by simp) n10833_0_0t9
private theorem n10833_0_0j4 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10833_valid endpointValue10834_valid endpointPass10833_4
private theorem n10833_0_0j10 : SpanFeatureComponent (atomOwner ⟨10833,by decide⟩) 138 (⟨953891,1382400,by decide,by decide⟩ : ℚ) (⟨61050259,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10833_valid endpointValue10834_valid endpointPass10833_10
theorem atomReplay10833 : Numerics.SpanFeatureBounds (atomOwner ⟨10833,by decide⟩) (atomSpan ⟨10833,by decide⟩) (atomLeft ⟨10833,by decide⟩) (atomRight ⟨10833,by decide⟩) := by
  have hs : atomSpan ⟨10833,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10833,by decide⟩ = (⟨953891,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10833,by decide⟩ = (⟨61050259,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10833_0_0j0
  · exact n10833_0_0j1
  · exact n10833_0_0j2
  · exact n10833_0_0j3
  · exact n10833_0_0j4
  · exact n10833_0_0j5
  · exact n10833_0_0j6
  · exact n10833_0_0j7
  · exact n10833_0_0j8
  · exact n10833_0_0j9
  · exact n10833_0_0j10
private theorem n10834_0_0j0 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t0
private theorem n10834_0_0j1 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t1
private theorem n10834_0_0j2 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t2
private theorem n10834_0_0j3 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t3
private theorem n10834_0_0j5 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t5
private theorem n10834_0_0j6 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10834_0_0v (fun _ => activeSpan138) n10834_0_0t6
private theorem n10834_0_0j7 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t7
private theorem n10834_0_0j8 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t8
private theorem n10834_0_0j9 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10834_0_0v (by simp) n10834_0_0t9
private theorem n10834_0_0j4 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10834_valid endpointValue10835_valid endpointPass10834_4
private theorem n10834_0_0j10 : SpanFeatureComponent (atomOwner ⟨10834,by decide⟩) 138 (⟨61050259,88473600,by decide,by decide⟩ : ℚ) (⟨488407789,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10834_valid endpointValue10835_valid endpointPass10834_10
theorem atomReplay10834 : Numerics.SpanFeatureBounds (atomOwner ⟨10834,by decide⟩) (atomSpan ⟨10834,by decide⟩) (atomLeft ⟨10834,by decide⟩) (atomRight ⟨10834,by decide⟩) := by
  have hs : atomSpan ⟨10834,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10834,by decide⟩ = (⟨61050259,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10834,by decide⟩ = (⟨488407789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10834_0_0j0
  · exact n10834_0_0j1
  · exact n10834_0_0j2
  · exact n10834_0_0j3
  · exact n10834_0_0j4
  · exact n10834_0_0j5
  · exact n10834_0_0j6
  · exact n10834_0_0j7
  · exact n10834_0_0j8
  · exact n10834_0_0j9
  · exact n10834_0_0j10
private theorem n10835_0_0j0 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t0
private theorem n10835_0_0j1 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t1
private theorem n10835_0_0j2 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t2
private theorem n10835_0_0j3 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t3
private theorem n10835_0_0j5 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t5
private theorem n10835_0_0j6 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10835_0_0v (fun _ => activeSpan138) n10835_0_0t6
private theorem n10835_0_0j7 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t7
private theorem n10835_0_0j8 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t8
private theorem n10835_0_0j9 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10835_0_0v (by simp) n10835_0_0t9
private theorem n10835_0_0j4 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10835_valid endpointValue10836_valid endpointPass10835_4
private theorem n10835_0_0j10 : SpanFeatureComponent (atomOwner ⟨10835,by decide⟩) 138 (⟨488407789,707788800,by decide,by decide⟩ : ℚ) (⟨282647,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10835_valid endpointValue10836_valid endpointPass10835_10
theorem atomReplay10835 : Numerics.SpanFeatureBounds (atomOwner ⟨10835,by decide⟩) (atomSpan ⟨10835,by decide⟩) (atomLeft ⟨10835,by decide⟩) (atomRight ⟨10835,by decide⟩) := by
  have hs : atomSpan ⟨10835,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10835,by decide⟩ = (⟨488407789,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10835,by decide⟩ = (⟨282647,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10835_0_0j0
  · exact n10835_0_0j1
  · exact n10835_0_0j2
  · exact n10835_0_0j3
  · exact n10835_0_0j4
  · exact n10835_0_0j5
  · exact n10835_0_0j6
  · exact n10835_0_0j7
  · exact n10835_0_0j8
  · exact n10835_0_0j9
  · exact n10835_0_0j10
private theorem n10836_0_0j0 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t0
private theorem n10836_0_0j1 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t1
private theorem n10836_0_0j2 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t2
private theorem n10836_0_0j3 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t3
private theorem n10836_0_0j5 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t5
private theorem n10836_0_0j6 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10836_0_0v (fun _ => activeSpan138) n10836_0_0t6
private theorem n10836_0_0j7 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t7
private theorem n10836_0_0j8 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t8
private theorem n10836_0_0j9 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10836_0_0v (by simp) n10836_0_0t9
private theorem n10836_0_0j4 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10836_valid endpointValue10837_valid endpointPass10836_4
private theorem n10836_0_0j10 : SpanFeatureComponent (atomOwner ⟨10836,by decide⟩) 138 (⟨282647,409600,by decide,by decide⟩ : ℚ) (⟨488420747,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10836_valid endpointValue10837_valid endpointPass10836_10
theorem atomReplay10836 : Numerics.SpanFeatureBounds (atomOwner ⟨10836,by decide⟩) (atomSpan ⟨10836,by decide⟩) (atomLeft ⟨10836,by decide⟩) (atomRight ⟨10836,by decide⟩) := by
  have hs : atomSpan ⟨10836,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10836,by decide⟩ = (⟨282647,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10836,by decide⟩ = (⟨488420747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10836_0_0j0
  · exact n10836_0_0j1
  · exact n10836_0_0j2
  · exact n10836_0_0j3
  · exact n10836_0_0j4
  · exact n10836_0_0j5
  · exact n10836_0_0j6
  · exact n10836_0_0j7
  · exact n10836_0_0j8
  · exact n10836_0_0j9
  · exact n10836_0_0j10
private theorem n10837_0_0j0 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t0
private theorem n10837_0_0j1 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t1
private theorem n10837_0_0j2 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t2
private theorem n10837_0_0j3 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t3
private theorem n10837_0_0j5 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t5
private theorem n10837_0_0j6 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10837_0_0v (fun _ => activeSpan138) n10837_0_0t6
private theorem n10837_0_0j7 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t7
private theorem n10837_0_0j8 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t8
private theorem n10837_0_0j9 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10837_0_0v (by simp) n10837_0_0t9
private theorem n10837_0_0j4 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10837_valid endpointValue10838_valid endpointPass10837_4
private theorem n10837_0_0j10 : SpanFeatureComponent (atomOwner ⟨10837,by decide⟩) 138 (⟨488420747,707788800,by decide,by decide⟩ : ℚ) (⟨61053497,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10837_valid endpointValue10838_valid endpointPass10837_10
theorem atomReplay10837 : Numerics.SpanFeatureBounds (atomOwner ⟨10837,by decide⟩) (atomSpan ⟨10837,by decide⟩) (atomLeft ⟨10837,by decide⟩) (atomRight ⟨10837,by decide⟩) := by
  have hs : atomSpan ⟨10837,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10837,by decide⟩ = (⟨488420747,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10837,by decide⟩ = (⟨61053497,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10837_0_0j0
  · exact n10837_0_0j1
  · exact n10837_0_0j2
  · exact n10837_0_0j3
  · exact n10837_0_0j4
  · exact n10837_0_0j5
  · exact n10837_0_0j6
  · exact n10837_0_0j7
  · exact n10837_0_0j8
  · exact n10837_0_0j9
  · exact n10837_0_0j10
private theorem n10838_0_0j0 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t0
private theorem n10838_0_0j1 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t1
private theorem n10838_0_0j2 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t2
private theorem n10838_0_0j3 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t3
private theorem n10838_0_0j5 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t5
private theorem n10838_0_0j6 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10838_0_0v (fun _ => activeSpan138) n10838_0_0t6
private theorem n10838_0_0j7 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t7
private theorem n10838_0_0j8 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t8
private theorem n10838_0_0j9 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10838_0_0v (by simp) n10838_0_0t9
private theorem n10838_0_0j4 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10838_valid endpointValue10839_valid endpointPass10838_4
private theorem n10838_0_0j10 : SpanFeatureComponent (atomOwner ⟨10838,by decide⟩) 138 (⟨61053497,88473600,by decide,by decide⟩ : ℚ) (⟨18090211,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10838_valid endpointValue10839_valid endpointPass10838_10
theorem atomReplay10838 : Numerics.SpanFeatureBounds (atomOwner ⟨10838,by decide⟩) (atomSpan ⟨10838,by decide⟩) (atomLeft ⟨10838,by decide⟩) (atomRight ⟨10838,by decide⟩) := by
  have hs : atomSpan ⟨10838,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10838,by decide⟩ = (⟨61053497,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10838,by decide⟩ = (⟨18090211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10838_0_0j0
  · exact n10838_0_0j1
  · exact n10838_0_0j2
  · exact n10838_0_0j3
  · exact n10838_0_0j4
  · exact n10838_0_0j5
  · exact n10838_0_0j6
  · exact n10838_0_0j7
  · exact n10838_0_0j8
  · exact n10838_0_0j9
  · exact n10838_0_0j10
private theorem n10839_0_0j0 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t0
private theorem n10839_0_0j1 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t1
private theorem n10839_0_0j2 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t2
private theorem n10839_0_0j3 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t3
private theorem n10839_0_0j5 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t5
private theorem n10839_0_0j6 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10839_0_0v (fun _ => activeSpan138) n10839_0_0t6
private theorem n10839_0_0j7 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t7
private theorem n10839_0_0j8 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t8
private theorem n10839_0_0j9 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10839_0_0v (by simp) n10839_0_0t9
private theorem n10839_0_0j4 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10839_valid endpointValue10840_valid endpointPass10839_4
private theorem n10839_0_0j10 : SpanFeatureComponent (atomOwner ⟨10839,by decide⟩) 138 (⟨18090211,26214400,by decide,by decide⟩ : ℚ) (⟨119249,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10839_valid endpointValue10840_valid endpointPass10839_10
theorem atomReplay10839 : Numerics.SpanFeatureBounds (atomOwner ⟨10839,by decide⟩) (atomSpan ⟨10839,by decide⟩) (atomLeft ⟨10839,by decide⟩) (atomRight ⟨10839,by decide⟩) := by
  have hs : atomSpan ⟨10839,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10839,by decide⟩ = (⟨18090211,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10839,by decide⟩ = (⟨119249,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10839_0_0j0
  · exact n10839_0_0j1
  · exact n10839_0_0j2
  · exact n10839_0_0j3
  · exact n10839_0_0j4
  · exact n10839_0_0j5
  · exact n10839_0_0j6
  · exact n10839_0_0j7
  · exact n10839_0_0j8
  · exact n10839_0_0j9
  · exact n10839_0_0j10
private theorem n10840_0_0j0 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t0
private theorem n10840_0_0j1 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t1
private theorem n10840_0_0j2 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t2
private theorem n10840_0_0j3 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t3
private theorem n10840_0_0j5 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t5
private theorem n10840_0_0j6 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10840_0_0v (fun _ => activeSpan138) n10840_0_0t6
private theorem n10840_0_0j7 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t7
private theorem n10840_0_0j8 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t8
private theorem n10840_0_0j9 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10840_0_0v (by simp) n10840_0_0t9
private theorem n10840_0_0j4 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10840_valid endpointValue10841_valid endpointPass10840_4
private theorem n10840_0_0j10 : SpanFeatureComponent (atomOwner ⟨10840,by decide⟩) 138 (⟨119249,172800,by decide,by decide⟩ : ℚ) (⟨488452591,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10840_valid endpointValue10841_valid endpointPass10840_10
theorem atomReplay10840 : Numerics.SpanFeatureBounds (atomOwner ⟨10840,by decide⟩) (atomSpan ⟨10840,by decide⟩) (atomLeft ⟨10840,by decide⟩) (atomRight ⟨10840,by decide⟩) := by
  have hs : atomSpan ⟨10840,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10840,by decide⟩ = (⟨119249,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10840,by decide⟩ = (⟨488452591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10840_0_0j0
  · exact n10840_0_0j1
  · exact n10840_0_0j2
  · exact n10840_0_0j3
  · exact n10840_0_0j4
  · exact n10840_0_0j5
  · exact n10840_0_0j6
  · exact n10840_0_0j7
  · exact n10840_0_0j8
  · exact n10840_0_0j9
  · exact n10840_0_0j10
private theorem n10841_0_0j0 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t0
private theorem n10841_0_0j1 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t1
private theorem n10841_0_0j2 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t2
private theorem n10841_0_0j3 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t3
private theorem n10841_0_0j5 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t5
private theorem n10841_0_0j6 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10841_0_0v (fun _ => activeSpan138) n10841_0_0t6
private theorem n10841_0_0j7 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t7
private theorem n10841_0_0j8 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t8
private theorem n10841_0_0j9 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10841_0_0v (by simp) n10841_0_0t9
private theorem n10841_0_0j4 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10841_valid endpointValue10842_valid endpointPass10841_4
private theorem n10841_0_0j10 : SpanFeatureComponent (atomOwner ⟨10841,by decide⟩) 138 (⟨488452591,707788800,by decide,by decide⟩ : ℚ) (⟨2261397,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10841_valid endpointValue10842_valid endpointPass10841_10
theorem atomReplay10841 : Numerics.SpanFeatureBounds (atomOwner ⟨10841,by decide⟩) (atomSpan ⟨10841,by decide⟩) (atomLeft ⟨10841,by decide⟩) (atomRight ⟨10841,by decide⟩) := by
  have hs : atomSpan ⟨10841,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10841,by decide⟩ = (⟨488452591,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10841,by decide⟩ = (⟨2261397,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10841_0_0j0
  · exact n10841_0_0j1
  · exact n10841_0_0j2
  · exact n10841_0_0j3
  · exact n10841_0_0j4
  · exact n10841_0_0j5
  · exact n10841_0_0j6
  · exact n10841_0_0j7
  · exact n10841_0_0j8
  · exact n10841_0_0j9
  · exact n10841_0_0j10
private theorem n10842_0_0j0 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t0
private theorem n10842_0_0j1 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t1
private theorem n10842_0_0j2 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t2
private theorem n10842_0_0j3 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t3
private theorem n10842_0_0j5 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t5
private theorem n10842_0_0j6 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10842_0_0v (fun _ => activeSpan138) n10842_0_0t6
private theorem n10842_0_0j7 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t7
private theorem n10842_0_0j8 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t8
private theorem n10842_0_0j9 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10842_0_0v (by simp) n10842_0_0t9
private theorem n10842_0_0j4 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10842_valid endpointValue10843_valid endpointPass10842_4
private theorem n10842_0_0j10 : SpanFeatureComponent (atomOwner ⟨10842,by decide⟩) 138 (⟨2261397,3276800,by decide,by decide⟩ : ℚ) (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10842_valid endpointValue10843_valid endpointPass10842_10
theorem atomReplay10842 : Numerics.SpanFeatureBounds (atomOwner ⟨10842,by decide⟩) (atomSpan ⟨10842,by decide⟩) (atomLeft ⟨10842,by decide⟩) (atomRight ⟨10842,by decide⟩) := by
  have hs : atomSpan ⟨10842,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10842,by decide⟩ = (⟨2261397,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10842,by decide⟩ = (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10842_0_0j0
  · exact n10842_0_0j1
  · exact n10842_0_0j2
  · exact n10842_0_0j3
  · exact n10842_0_0j4
  · exact n10842_0_0j5
  · exact n10842_0_0j6
  · exact n10842_0_0j7
  · exact n10842_0_0j8
  · exact n10842_0_0j9
  · exact n10842_0_0j10
private theorem n10843_0_0j0 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t0
private theorem n10843_0_0j1 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t1
private theorem n10843_0_0j2 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t2
private theorem n10843_0_0j3 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t3
private theorem n10843_0_0j5 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t5
private theorem n10843_0_0j6 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10843_0_0v (fun _ => activeSpan138) n10843_0_0t6
private theorem n10843_0_0j7 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t7
private theorem n10843_0_0j8 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t8
private theorem n10843_0_0j9 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10843_0_0v (by simp) n10843_0_0t9
private theorem n10843_0_0j4 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10843_valid endpointValue10844_valid endpointPass10843_4
private theorem n10843_0_0j10 : SpanFeatureComponent (atomOwner ⟨10843,by decide⟩) 138 (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) (⟨488471381,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10843_valid endpointValue10844_valid endpointPass10843_10
theorem atomReplay10843 : Numerics.SpanFeatureBounds (atomOwner ⟨10843,by decide⟩) (atomSpan ⟨10843,by decide⟩) (atomLeft ⟨10843,by decide⟩) (atomRight ⟨10843,by decide⟩) := by
  have hs : atomSpan ⟨10843,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10843,by decide⟩ = (⟨3907732067,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10843,by decide⟩ = (⟨488471381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10843_0_0j0
  · exact n10843_0_0j1
  · exact n10843_0_0j2
  · exact n10843_0_0j3
  · exact n10843_0_0j4
  · exact n10843_0_0j5
  · exact n10843_0_0j6
  · exact n10843_0_0j7
  · exact n10843_0_0j8
  · exact n10843_0_0j9
  · exact n10843_0_0j10
private theorem n10844_0_0j0 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t0
private theorem n10844_0_0j1 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t1
private theorem n10844_0_0j2 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t2
private theorem n10844_0_0j3 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t3
private theorem n10844_0_0j5 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t5
private theorem n10844_0_0j6 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10844_0_0v (fun _ => activeSpan138) n10844_0_0t6
private theorem n10844_0_0j7 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t7
private theorem n10844_0_0j8 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t8
private theorem n10844_0_0j9 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10844_0_0v (by simp) n10844_0_0t9
private theorem n10844_0_0j4 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10844_valid endpointValue10845_valid endpointPass10844_4
private theorem n10844_0_0j10 : SpanFeatureComponent (atomOwner ⟨10844,by decide⟩) 138 (⟨488471381,707788800,by decide,by decide⟩ : ℚ) (⟨144733739,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10844_valid endpointValue10845_valid endpointPass10844_10
theorem atomReplay10844 : Numerics.SpanFeatureBounds (atomOwner ⟨10844,by decide⟩) (atomSpan ⟨10844,by decide⟩) (atomLeft ⟨10844,by decide⟩) (atomRight ⟨10844,by decide⟩) := by
  have hs : atomSpan ⟨10844,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10844,by decide⟩ = (⟨488471381,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10844,by decide⟩ = (⟨144733739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10844_0_0j0
  · exact n10844_0_0j1
  · exact n10844_0_0j2
  · exact n10844_0_0j3
  · exact n10844_0_0j4
  · exact n10844_0_0j5
  · exact n10844_0_0j6
  · exact n10844_0_0j7
  · exact n10844_0_0j8
  · exact n10844_0_0j9
  · exact n10844_0_0j10
private theorem n10845_0_0j0 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t0
private theorem n10845_0_0j1 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t1
private theorem n10845_0_0j2 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t2
private theorem n10845_0_0j3 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t3
private theorem n10845_0_0j5 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t5
private theorem n10845_0_0j6 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10845_0_0v (fun _ => activeSpan138) n10845_0_0t6
private theorem n10845_0_0j7 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t7
private theorem n10845_0_0j8 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t8
private theorem n10845_0_0j9 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10845_0_0v (by simp) n10845_0_0t9
private theorem n10845_0_0j4 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10845_valid endpointValue10846_valid endpointPass10845_4
private theorem n10845_0_0j10 : SpanFeatureComponent (atomOwner ⟨10845,by decide⟩) 138 (⟨144733739,209715200,by decide,by decide⟩ : ℚ) (⟨7632523,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10845_valid endpointValue10846_valid endpointPass10845_10
theorem atomReplay10845 : Numerics.SpanFeatureBounds (atomOwner ⟨10845,by decide⟩) (atomSpan ⟨10845,by decide⟩) (atomLeft ⟨10845,by decide⟩) (atomRight ⟨10845,by decide⟩) := by
  have hs : atomSpan ⟨10845,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10845,by decide⟩ = (⟨144733739,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10845,by decide⟩ = (⟨7632523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10845_0_0j0
  · exact n10845_0_0j1
  · exact n10845_0_0j2
  · exact n10845_0_0j3
  · exact n10845_0_0j4
  · exact n10845_0_0j5
  · exact n10845_0_0j6
  · exact n10845_0_0j7
  · exact n10845_0_0j8
  · exact n10845_0_0j9
  · exact n10845_0_0j10
private theorem n10846_0_0j0 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t0
private theorem n10846_0_0j1 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t1
private theorem n10846_0_0j2 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t2
private theorem n10846_0_0j3 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t3
private theorem n10846_0_0j5 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t5
private theorem n10846_0_0j6 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10846_0_0v (fun _ => activeSpan138) n10846_0_0t6
private theorem n10846_0_0j7 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t7
private theorem n10846_0_0j8 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t8
private theorem n10846_0_0j9 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10846_0_0v (by simp) n10846_0_0t9
private theorem n10846_0_0j4 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10846_valid endpointValue10847_valid endpointPass10846_4
private theorem n10846_0_0j10 : SpanFeatureComponent (atomOwner ⟨10846,by decide⟩) 138 (⟨7632523,11059200,by decide,by decide⟩ : ℚ) (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10846_valid endpointValue10847_valid endpointPass10846_10
theorem atomReplay10846 : Numerics.SpanFeatureBounds (atomOwner ⟨10846,by decide⟩) (atomSpan ⟨10846,by decide⟩) (atomLeft ⟨10846,by decide⟩) (atomRight ⟨10846,by decide⟩) := by
  have hs : atomSpan ⟨10846,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10846,by decide⟩ = (⟨7632523,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10846,by decide⟩ = (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10846_0_0j0
  · exact n10846_0_0j1
  · exact n10846_0_0j2
  · exact n10846_0_0j3
  · exact n10846_0_0j4
  · exact n10846_0_0j5
  · exact n10846_0_0j6
  · exact n10846_0_0j7
  · exact n10846_0_0j8
  · exact n10846_0_0j9
  · exact n10846_0_0j10
private theorem n10847_0_0j0 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t0
private theorem n10847_0_0j1 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t1
private theorem n10847_0_0j2 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t2
private theorem n10847_0_0j3 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t3
private theorem n10847_0_0j5 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t5
private theorem n10847_0_0j6 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes138) n10847_0_0v (fun _ => activeSpan138) n10847_0_0t6
private theorem n10847_0_0j7 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t7
private theorem n10847_0_0j8 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t8
private theorem n10847_0_0j9 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n10847_0_0v (by simp) n10847_0_0t9
private theorem n10847_0_0j4 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion145.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue10847_valid endpointValue10848_valid endpointPass10847_4
private theorem n10847_0_0j10 : SpanFeatureComponent (atomOwner ⟨10847,by decide⟩) 138 (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) (⟨18092297,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion393.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue10847_valid endpointValue10848_valid endpointPass10847_10
theorem atomReplay10847 : Numerics.SpanFeatureBounds (atomOwner ⟨10847,by decide⟩) (atomSpan ⟨10847,by decide⟩) (atomLeft ⟨10847,by decide⟩) (atomRight ⟨10847,by decide⟩) := by
  have hs : atomSpan ⟨10847,by decide⟩ = 138 := by decide +kernel
  have hl : atomLeft ⟨10847,by decide⟩ = (⟨3907893511,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨10847,by decide⟩ = (⟨18092297,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n10847_0_0j0
  · exact n10847_0_0j1
  · exact n10847_0_0j2
  · exact n10847_0_0j3
  · exact n10847_0_0j4
  · exact n10847_0_0j5
  · exact n10847_0_0j6
  · exact n10847_0_0j7
  · exact n10847_0_0j8
  · exact n10847_0_0j9
  · exact n10847_0_0j10

theorem replayPart338 : CoversIndices AtomReplayed 10816 10848 := by
  refine coversIndices_of_fin (P := AtomReplayed) 10816 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay10816
  · intro h
    exact atomReplay10817
  · intro h
    exact atomReplay10818
  · intro h
    exact atomReplay10819
  · intro h
    exact atomReplay10820
  · intro h
    exact atomReplay10821
  · intro h
    exact atomReplay10822
  · intro h
    exact atomReplay10823
  · intro h
    exact atomReplay10824
  · intro h
    exact atomReplay10825
  · intro h
    exact atomReplay10826
  · intro h
    exact atomReplay10827
  · intro h
    exact atomReplay10828
  · intro h
    exact atomReplay10829
  · intro h
    exact atomReplay10830
  · intro h
    exact atomReplay10831
  · intro h
    exact atomReplay10832
  · intro h
    exact atomReplay10833
  · intro h
    exact atomReplay10834
  · intro h
    exact atomReplay10835
  · intro h
    exact atomReplay10836
  · intro h
    exact atomReplay10837
  · intro h
    exact atomReplay10838
  · intro h
    exact atomReplay10839
  · intro h
    exact atomReplay10840
  · intro h
    exact atomReplay10841
  · intro h
    exact atomReplay10842
  · intro h
    exact atomReplay10843
  · intro h
    exact atomReplay10844
  · intro h
    exact atomReplay10845
  · intro h
    exact atomReplay10846
  · intro h
    exact atomReplay10847
end Frankl.CertificateFeature
