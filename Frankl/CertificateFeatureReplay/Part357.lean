import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part357
import Frankl.CertificateFeatureReplay.Part355
import Frankl.CertificateActiveSets.Part034
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11424_0_0j0 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t0
private theorem n11424_0_0j1 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t1
private theorem n11424_0_0j2 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t2
private theorem n11424_0_0j3 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t3
private theorem n11424_0_0j5 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t5
private theorem n11424_0_0j6 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11424_0_0v (fun _ => activeSpan139) n11424_0_0t6
private theorem n11424_0_0j7 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t7
private theorem n11424_0_0j8 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t8
private theorem n11424_0_0j9 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11424_0_0v (by simp) n11424_0_0t9
private theorem n11424_0_0j4 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11424_valid endpointValue11425_valid endpointPass11424_4
private theorem n11424_0_0j10 : SpanFeatureComponent (atomOwner ⟨11424,by decide⟩) 139 (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11424_valid endpointValue11425_valid endpointPass11424_10
theorem atomReplay11424 : Numerics.SpanFeatureBounds (atomOwner ⟨11424,by decide⟩) (atomSpan ⟨11424,by decide⟩) (atomLeft ⟨11424,by decide⟩) (atomRight ⟨11424,by decide⟩) := by
  have hs : atomSpan ⟨11424,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11424,by decide⟩ = (⟨789473423,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11424,by decide⟩ = (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11424_0_0j0
  · exact n11424_0_0j1
  · exact n11424_0_0j2
  · exact n11424_0_0j3
  · exact n11424_0_0j4
  · exact n11424_0_0j5
  · exact n11424_0_0j6
  · exact n11424_0_0j7
  · exact n11424_0_0j8
  · exact n11424_0_0j9
  · exact n11424_0_0j10
private theorem n11425_0_0j0 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t0
private theorem n11425_0_0j1 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t1
private theorem n11425_0_0j2 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t2
private theorem n11425_0_0j3 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t3
private theorem n11425_0_0j5 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t5
private theorem n11425_0_0j6 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11425_0_0v (fun _ => activeSpan139) n11425_0_0t6
private theorem n11425_0_0j7 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t7
private theorem n11425_0_0j8 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t8
private theorem n11425_0_0j9 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11425_0_0v (by simp) n11425_0_0t9
private theorem n11425_0_0j4 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11425_valid endpointValue11426_valid endpointPass11425_4
private theorem n11425_0_0j10 : SpanFeatureComponent (atomOwner ⟨11425,by decide⟩) 139 (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) (⟨3655071,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11425_valid endpointValue11426_valid endpointPass11425_10
theorem atomReplay11425 : Numerics.SpanFeatureBounds (atomOwner ⟨11425,by decide⟩) (atomSpan ⟨11425,by decide⟩) (atomLeft ⟨11425,by decide⟩) (atomRight ⟨11425,by decide⟩) := by
  have hs : atomSpan ⟨11425,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11425,by decide⟩ = (⟨31579375069,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11425,by decide⟩ = (⟨3655071,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11425_0_0j0
  · exact n11425_0_0j1
  · exact n11425_0_0j2
  · exact n11425_0_0j3
  · exact n11425_0_0j4
  · exact n11425_0_0j5
  · exact n11425_0_0j6
  · exact n11425_0_0j7
  · exact n11425_0_0j8
  · exact n11425_0_0j9
  · exact n11425_0_0j10
private theorem n11426_0_0j0 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t0
private theorem n11426_0_0j1 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t1
private theorem n11426_0_0j2 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t2
private theorem n11426_0_0j3 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t3
private theorem n11426_0_0j5 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t5
private theorem n11426_0_0j6 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11426_0_0v (fun _ => activeSpan139) n11426_0_0t6
private theorem n11426_0_0j7 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t7
private theorem n11426_0_0j8 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t8
private theorem n11426_0_0j9 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11426_0_0v (by simp) n11426_0_0t9
private theorem n11426_0_0j4 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11426_valid endpointValue11427_valid endpointPass11426_4
private theorem n11426_0_0j10 : SpanFeatureComponent (atomOwner ⟨11426,by decide⟩) 139 (⟨3655071,5242880,by decide,by decide⟩ : ℚ) (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11426_valid endpointValue11427_valid endpointPass11426_10
theorem atomReplay11426 : Numerics.SpanFeatureBounds (atomOwner ⟨11426,by decide⟩) (atomSpan ⟨11426,by decide⟩) (atomLeft ⟨11426,by decide⟩) (atomRight ⟨11426,by decide⟩) := by
  have hs : atomSpan ⟨11426,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11426,by decide⟩ = (⟨3655071,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11426,by decide⟩ = (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11426_0_0j0
  · exact n11426_0_0j1
  · exact n11426_0_0j2
  · exact n11426_0_0j3
  · exact n11426_0_0j4
  · exact n11426_0_0j5
  · exact n11426_0_0j6
  · exact n11426_0_0j7
  · exact n11426_0_0j8
  · exact n11426_0_0j9
  · exact n11426_0_0j10
private theorem n11427_0_0j0 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t0
private theorem n11427_0_0j1 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t1
private theorem n11427_0_0j2 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t2
private theorem n11427_0_0j3 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t3
private theorem n11427_0_0j5 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t5
private theorem n11427_0_0j6 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11427_0_0v (fun _ => activeSpan139) n11427_0_0t6
private theorem n11427_0_0j7 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t7
private theorem n11427_0_0j8 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t8
private theorem n11427_0_0j9 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11427_0_0v (by simp) n11427_0_0t9
private theorem n11427_0_0j4 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11427_valid endpointValue11428_valid endpointPass11427_4
private theorem n11427_0_0j10 : SpanFeatureComponent (atomOwner ⟨11427,by decide⟩) 139 (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11427_valid endpointValue11428_valid endpointPass11427_10
theorem atomReplay11427 : Numerics.SpanFeatureBounds (atomOwner ⟨11427,by decide⟩) (atomSpan ⟨11427,by decide⟩) (atomLeft ⟨11427,by decide⟩) (atomRight ⟨11427,by decide⟩) := by
  have hs : atomSpan ⟨11427,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11427,by decide⟩ = (⟨31580252027,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11427,by decide⟩ = (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11427_0_0j0
  · exact n11427_0_0j1
  · exact n11427_0_0j2
  · exact n11427_0_0j3
  · exact n11427_0_0j4
  · exact n11427_0_0j5
  · exact n11427_0_0j6
  · exact n11427_0_0j7
  · exact n11427_0_0j8
  · exact n11427_0_0j9
  · exact n11427_0_0j10
private theorem n11428_0_0j0 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t0
private theorem n11428_0_0j1 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t1
private theorem n11428_0_0j2 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t2
private theorem n11428_0_0j3 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t3
private theorem n11428_0_0j5 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t5
private theorem n11428_0_0j6 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11428_0_0v (fun _ => activeSpan139) n11428_0_0t6
private theorem n11428_0_0j7 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t7
private theorem n11428_0_0j8 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t8
private theorem n11428_0_0j9 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11428_0_0v (by simp) n11428_0_0t9
private theorem n11428_0_0j4 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11428_valid endpointValue11429_valid endpointPass11428_4
private theorem n11428_0_0j10 : SpanFeatureComponent (atomOwner ⟨11428,by decide⟩) 139 (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) (⟨46786859,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11428_valid endpointValue11429_valid endpointPass11428_10
theorem atomReplay11428 : Numerics.SpanFeatureBounds (atomOwner ⟨11428,by decide⟩) (atomSpan ⟨11428,by decide⟩) (atomLeft ⟨11428,by decide⟩) (atomRight ⟨11428,by decide⟩) := by
  have hs : atomSpan ⟨11428,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11428,by decide⟩ = (⟨3947586353,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11428,by decide⟩ = (⟨46786859,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11428_0_0j0
  · exact n11428_0_0j1
  · exact n11428_0_0j2
  · exact n11428_0_0j3
  · exact n11428_0_0j4
  · exact n11428_0_0j5
  · exact n11428_0_0j6
  · exact n11428_0_0j7
  · exact n11428_0_0j8
  · exact n11428_0_0j9
  · exact n11428_0_0j10
private theorem n11429_0_0j0 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t0
private theorem n11429_0_0j1 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t1
private theorem n11429_0_0j2 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t2
private theorem n11429_0_0j3 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t3
private theorem n11429_0_0j5 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t5
private theorem n11429_0_0j6 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11429_0_0v (fun _ => activeSpan139) n11429_0_0t6
private theorem n11429_0_0j7 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t7
private theorem n11429_0_0j8 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t8
private theorem n11429_0_0j9 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11429_0_0v (by simp) n11429_0_0t9
private theorem n11429_0_0j4 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11429_valid endpointValue11430_valid endpointPass11429_4
private theorem n11429_0_0j10 : SpanFeatureComponent (atomOwner ⟨11429,by decide⟩) 139 (⟨46786859,67108864,by decide,by decide⟩ : ℚ) (⟨963793,1382400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11429_valid endpointValue11430_valid endpointPass11429_10
theorem atomReplay11429 : Numerics.SpanFeatureBounds (atomOwner ⟨11429,by decide⟩) (atomSpan ⟨11429,by decide⟩) (atomLeft ⟨11429,by decide⟩) (atomRight ⟨11429,by decide⟩) := by
  have hs : atomSpan ⟨11429,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11429,by decide⟩ = (⟨46786859,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11429,by decide⟩ = (⟨963793,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11429_0_0j0
  · exact n11429_0_0j1
  · exact n11429_0_0j2
  · exact n11429_0_0j3
  · exact n11429_0_0j4
  · exact n11429_0_0j5
  · exact n11429_0_0j6
  · exact n11429_0_0j7
  · exact n11429_0_0j8
  · exact n11429_0_0j9
  · exact n11429_0_0j10
private theorem n11430_0_0j0 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t0
private theorem n11430_0_0j1 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t1
private theorem n11430_0_0j2 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t2
private theorem n11430_0_0j3 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t3
private theorem n11430_0_0j5 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t5
private theorem n11430_0_0j6 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11430_0_0v (fun _ => activeSpan139) n11430_0_0t6
private theorem n11430_0_0j7 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t7
private theorem n11430_0_0j8 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t8
private theorem n11430_0_0j9 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11430_0_0v (by simp) n11430_0_0t9
private theorem n11430_0_0j4 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11430_valid endpointValue11431_valid endpointPass11430_4
private theorem n11430_0_0j10 : SpanFeatureComponent (atomOwner ⟨11430,by decide⟩) 139 (⟨963793,1382400,by decide,by decide⟩ : ℚ) (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11430_valid endpointValue11431_valid endpointPass11430_10
theorem atomReplay11430 : Numerics.SpanFeatureBounds (atomOwner ⟨11430,by decide⟩) (atomSpan ⟨11430,by decide⟩) (atomLeft ⟨11430,by decide⟩) (atomRight ⟨11430,by decide⟩) := by
  have hs : atomSpan ⟨11430,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11430,by decide⟩ = (⟨963793,1382400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11430,by decide⟩ = (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11430_0_0j0
  · exact n11430_0_0j1
  · exact n11430_0_0j2
  · exact n11430_0_0j3
  · exact n11430_0_0j4
  · exact n11430_0_0j5
  · exact n11430_0_0j6
  · exact n11430_0_0j7
  · exact n11430_0_0j8
  · exact n11430_0_0j9
  · exact n11430_0_0j10
private theorem n11431_0_0j0 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t0
private theorem n11431_0_0j1 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t1
private theorem n11431_0_0j2 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t2
private theorem n11431_0_0j3 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t3
private theorem n11431_0_0j5 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t5
private theorem n11431_0_0j6 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11431_0_0v (fun _ => activeSpan139) n11431_0_0t6
private theorem n11431_0_0j7 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t7
private theorem n11431_0_0j8 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t8
private theorem n11431_0_0j9 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11431_0_0v (by simp) n11431_0_0t9
private theorem n11431_0_0j4 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11431_valid endpointValue11432_valid endpointPass11431_4
private theorem n11431_0_0j10 : SpanFeatureComponent (atomOwner ⟨11431,by decide⟩) 139 (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) (⟨146215037,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11431_valid endpointValue11432_valid endpointPass11431_10
theorem atomReplay11431 : Numerics.SpanFeatureBounds (atomOwner ⟨11431,by decide⟩) (atomSpan ⟨11431,by decide⟩) (atomLeft ⟨11431,by decide⟩) (atomRight ⟨11431,by decide⟩) := by
  have hs : atomSpan ⟨11431,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11431,by decide⟩ = (⟨6316401683,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11431,by decide⟩ = (⟨146215037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11431_0_0j0
  · exact n11431_0_0j1
  · exact n11431_0_0j2
  · exact n11431_0_0j3
  · exact n11431_0_0j4
  · exact n11431_0_0j5
  · exact n11431_0_0j6
  · exact n11431_0_0j7
  · exact n11431_0_0j8
  · exact n11431_0_0j9
  · exact n11431_0_0j10
private theorem n11432_0_0j0 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t0
private theorem n11432_0_0j1 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t1
private theorem n11432_0_0j2 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t2
private theorem n11432_0_0j3 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t3
private theorem n11432_0_0j5 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t5
private theorem n11432_0_0j6 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11432_0_0v (fun _ => activeSpan139) n11432_0_0t6
private theorem n11432_0_0j7 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t7
private theorem n11432_0_0j8 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t8
private theorem n11432_0_0j9 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11432_0_0v (by simp) n11432_0_0t9
private theorem n11432_0_0j4 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11432_valid endpointValue11433_valid endpointPass11432_4
private theorem n11432_0_0j10 : SpanFeatureComponent (atomOwner ⟨11432,by decide⟩) 139 (⟨146215037,209715200,by decide,by decide⟩ : ℚ) (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11432_valid endpointValue11433_valid endpointPass11432_10
theorem atomReplay11432 : Numerics.SpanFeatureBounds (atomOwner ⟨11432,by decide⟩) (atomSpan ⟨11432,by decide⟩) (atomLeft ⟨11432,by decide⟩) (atomRight ⟨11432,by decide⟩) := by
  have hs : atomSpan ⟨11432,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11432,by decide⟩ = (⟨146215037,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11432,by decide⟩ = (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11432_0_0j0
  · exact n11432_0_0j1
  · exact n11432_0_0j2
  · exact n11432_0_0j3
  · exact n11432_0_0j4
  · exact n11432_0_0j5
  · exact n11432_0_0j6
  · exact n11432_0_0j7
  · exact n11432_0_0j8
  · exact n11432_0_0j9
  · exact n11432_0_0j10
private theorem n11433_0_0j0 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t0
private theorem n11433_0_0j1 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t1
private theorem n11433_0_0j2 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t2
private theorem n11433_0_0j3 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t3
private theorem n11433_0_0j5 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t5
private theorem n11433_0_0j6 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11433_0_0v (fun _ => activeSpan139) n11433_0_0t6
private theorem n11433_0_0j7 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t7
private theorem n11433_0_0j8 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t8
private theorem n11433_0_0j9 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11433_0_0v (by simp) n11433_0_0t9
private theorem n11433_0_0j4 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11433_valid endpointValue11434_valid endpointPass11433_4
private theorem n11433_0_0j10 : SpanFeatureComponent (atomOwner ⟨11433,by decide⟩) 139 (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) (⟨98697899,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11433_valid endpointValue11434_valid endpointPass11433_10
theorem atomReplay11433 : Numerics.SpanFeatureBounds (atomOwner ⟨11433,by decide⟩) (atomSpan ⟨11433,by decide⟩) (atomLeft ⟨11433,by decide⟩) (atomRight ⟨11433,by decide⟩) := by
  have hs : atomSpan ⟨11433,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11433,by decide⟩ = (⟨31582887749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11433,by decide⟩ = (⟨98697899,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11433_0_0j0
  · exact n11433_0_0j1
  · exact n11433_0_0j2
  · exact n11433_0_0j3
  · exact n11433_0_0j4
  · exact n11433_0_0j5
  · exact n11433_0_0j6
  · exact n11433_0_0j7
  · exact n11433_0_0j8
  · exact n11433_0_0j9
  · exact n11433_0_0j10
private theorem n11434_0_0j0 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t0
private theorem n11434_0_0j1 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t1
private theorem n11434_0_0j2 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t2
private theorem n11434_0_0j3 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t3
private theorem n11434_0_0j5 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t5
private theorem n11434_0_0j6 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11434_0_0v (fun _ => activeSpan139) n11434_0_0t6
private theorem n11434_0_0j7 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t7
private theorem n11434_0_0j8 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t8
private theorem n11434_0_0j9 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11434_0_0v (by simp) n11434_0_0t9
private theorem n11434_0_0j4 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11434_valid endpointValue11435_valid endpointPass11434_4
private theorem n11434_0_0j10 : SpanFeatureComponent (atomOwner ⟨11434,by decide⟩) 139 (⟨98697899,141557760,by decide,by decide⟩ : ℚ) (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11434_valid endpointValue11435_valid endpointPass11434_10
theorem atomReplay11434 : Numerics.SpanFeatureBounds (atomOwner ⟨11434,by decide⟩) (atomSpan ⟨11434,by decide⟩) (atomLeft ⟨11434,by decide⟩) (atomRight ⟨11434,by decide⟩) := by
  have hs : atomSpan ⟨11434,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11434,by decide⟩ = (⟨98697899,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11434,by decide⟩ = (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11434_0_0j0
  · exact n11434_0_0j1
  · exact n11434_0_0j2
  · exact n11434_0_0j3
  · exact n11434_0_0j4
  · exact n11434_0_0j5
  · exact n11434_0_0j6
  · exact n11434_0_0j7
  · exact n11434_0_0j8
  · exact n11434_0_0j9
  · exact n11434_0_0j10
private theorem n11435_0_0j0 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t0
private theorem n11435_0_0j1 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t1
private theorem n11435_0_0j2 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t2
private theorem n11435_0_0j3 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t3
private theorem n11435_0_0j5 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t5
private theorem n11435_0_0j6 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11435_0_0v (fun _ => activeSpan139) n11435_0_0t6
private theorem n11435_0_0j7 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t7
private theorem n11435_0_0j8 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t8
private theorem n11435_0_0j9 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11435_0_0v (by simp) n11435_0_0t9
private theorem n11435_0_0j4 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11435_valid endpointValue11436_valid endpointPass11435_4
private theorem n11435_0_0j10 : SpanFeatureComponent (atomOwner ⟨11435,by decide⟩) 139 (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11435_valid endpointValue11436_valid endpointPass11435_10
theorem atomReplay11435 : Numerics.SpanFeatureBounds (atomOwner ⟨11435,by decide⟩) (atomSpan ⟨11435,by decide⟩) (atomLeft ⟨11435,by decide⟩) (atomRight ⟨11435,by decide⟩) := by
  have hs : atomSpan ⟨11435,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11435,by decide⟩ = (⟨1169769177,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11435,by decide⟩ = (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11435_0_0j0
  · exact n11435_0_0j1
  · exact n11435_0_0j2
  · exact n11435_0_0j3
  · exact n11435_0_0j4
  · exact n11435_0_0j5
  · exact n11435_0_0j6
  · exact n11435_0_0j7
  · exact n11435_0_0j8
  · exact n11435_0_0j9
  · exact n11435_0_0j10
private theorem n11436_0_0j0 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t0
private theorem n11436_0_0j1 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t1
private theorem n11436_0_0j2 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t2
private theorem n11436_0_0j3 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t3
private theorem n11436_0_0j5 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t5
private theorem n11436_0_0j6 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11436_0_0v (fun _ => activeSpan139) n11436_0_0t6
private theorem n11436_0_0j7 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t7
private theorem n11436_0_0j8 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t8
private theorem n11436_0_0j9 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11436_0_0v (by simp) n11436_0_0t9
private theorem n11436_0_0j4 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11436_valid endpointValue11437_valid endpointPass11436_4
private theorem n11436_0_0j10 : SpanFeatureComponent (atomOwner ⟨11436,by decide⟩) 139 (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11436_valid endpointValue11437_valid endpointPass11436_10
theorem atomReplay11436 : Numerics.SpanFeatureBounds (atomOwner ⟨11436,by decide⟩) (atomSpan ⟨11436,by decide⟩) (atomLeft ⟨11436,by decide⟩) (atomRight ⟨11436,by decide⟩) := by
  have hs : atomSpan ⟨11436,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11436,by decide⟩ = (⟨789605201,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11436,by decide⟩ = (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11436_0_0j0
  · exact n11436_0_0j1
  · exact n11436_0_0j2
  · exact n11436_0_0j3
  · exact n11436_0_0j4
  · exact n11436_0_0j5
  · exact n11436_0_0j6
  · exact n11436_0_0j7
  · exact n11436_0_0j8
  · exact n11436_0_0j9
  · exact n11436_0_0j10
private theorem n11437_0_0j0 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t0
private theorem n11437_0_0j1 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t1
private theorem n11437_0_0j2 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t2
private theorem n11437_0_0j3 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t3
private theorem n11437_0_0j5 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t5
private theorem n11437_0_0j6 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11437_0_0v (fun _ => activeSpan139) n11437_0_0t6
private theorem n11437_0_0j7 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t7
private theorem n11437_0_0j8 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t8
private theorem n11437_0_0j9 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11437_0_0v (by simp) n11437_0_0t9
private theorem n11437_0_0j4 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11437_valid endpointValue11438_valid endpointPass11437_4
private theorem n11437_0_0j10 : SpanFeatureComponent (atomOwner ⟨11437,by decide⟩) 139 (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) (⟨2284801,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11437_valid endpointValue11438_valid endpointPass11437_10
theorem atomReplay11437 : Numerics.SpanFeatureBounds (atomOwner ⟨11437,by decide⟩) (atomSpan ⟨11437,by decide⟩) (atomLeft ⟨11437,by decide⟩) (atomRight ⟨11437,by decide⟩) := by
  have hs : atomSpan ⟨11437,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11437,by decide⟩ = (⟨31584648457,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11437,by decide⟩ = (⟨2284801,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11437_0_0j0
  · exact n11437_0_0j1
  · exact n11437_0_0j2
  · exact n11437_0_0j3
  · exact n11437_0_0j4
  · exact n11437_0_0j5
  · exact n11437_0_0j6
  · exact n11437_0_0j7
  · exact n11437_0_0j8
  · exact n11437_0_0j9
  · exact n11437_0_0j10
private theorem n11438_0_0j0 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t0
private theorem n11438_0_0j1 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t1
private theorem n11438_0_0j2 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t2
private theorem n11438_0_0j3 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t3
private theorem n11438_0_0j5 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t5
private theorem n11438_0_0j6 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11438_0_0v (fun _ => activeSpan139) n11438_0_0t6
private theorem n11438_0_0j7 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t7
private theorem n11438_0_0j8 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t8
private theorem n11438_0_0j9 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11438_0_0v (by simp) n11438_0_0t9
private theorem n11438_0_0j4 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11438_valid endpointValue11439_valid endpointPass11438_4
private theorem n11438_0_0j10 : SpanFeatureComponent (atomOwner ⟨11438,by decide⟩) 139 (⟨2284801,3276800,by decide,by decide⟩ : ℚ) (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11438_valid endpointValue11439_valid endpointPass11438_10
theorem atomReplay11438 : Numerics.SpanFeatureBounds (atomOwner ⟨11438,by decide⟩) (atomSpan ⟨11438,by decide⟩) (atomLeft ⟨11438,by decide⟩) (atomRight ⟨11438,by decide⟩) := by
  have hs : atomSpan ⟨11438,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11438,by decide⟩ = (⟨2284801,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11438,by decide⟩ = (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11438_0_0j0
  · exact n11438_0_0j1
  · exact n11438_0_0j2
  · exact n11438_0_0j3
  · exact n11438_0_0j4
  · exact n11438_0_0j5
  · exact n11438_0_0j6
  · exact n11438_0_0j7
  · exact n11438_0_0j8
  · exact n11438_0_0j9
  · exact n11438_0_0j10
private theorem n11439_0_0j0 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t0
private theorem n11439_0_0j1 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t1
private theorem n11439_0_0j2 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t2
private theorem n11439_0_0j3 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t3
private theorem n11439_0_0j5 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t5
private theorem n11439_0_0j6 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11439_0_0v (fun _ => activeSpan139) n11439_0_0t6
private theorem n11439_0_0j7 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t7
private theorem n11439_0_0j8 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t8
private theorem n11439_0_0j9 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11439_0_0v (by simp) n11439_0_0t9
private theorem n11439_0_0j4 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11439_valid endpointValue11440_valid endpointPass11439_4
private theorem n11439_0_0j10 : SpanFeatureComponent (atomOwner ⟨11439,by decide⟩) 139 (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11439_valid endpointValue11440_valid endpointPass11439_10
theorem atomReplay11439 : Numerics.SpanFeatureBounds (atomOwner ⟨11439,by decide⟩) (atomSpan ⟨11439,by decide⟩) (atomLeft ⟨11439,by decide⟩) (atomRight ⟨11439,by decide⟩) := by
  have hs : atomSpan ⟨11439,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11439,by decide⟩ = (⟨6317105947,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11439,by decide⟩ = (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11439_0_0j0
  · exact n11439_0_0j1
  · exact n11439_0_0j2
  · exact n11439_0_0j3
  · exact n11439_0_0j4
  · exact n11439_0_0j5
  · exact n11439_0_0j6
  · exact n11439_0_0j7
  · exact n11439_0_0j8
  · exact n11439_0_0j9
  · exact n11439_0_0j10
private theorem n11440_0_0j0 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t0
private theorem n11440_0_0j1 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t1
private theorem n11440_0_0j2 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t2
private theorem n11440_0_0j3 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t3
private theorem n11440_0_0j5 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t5
private theorem n11440_0_0j6 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11440_0_0v (fun _ => activeSpan139) n11440_0_0t6
private theorem n11440_0_0j7 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t7
private theorem n11440_0_0j8 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t8
private theorem n11440_0_0j9 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11440_0_0v (by simp) n11440_0_0t9
private theorem n11440_0_0j4 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11440_valid endpointValue11441_valid endpointPass11440_4
private theorem n11440_0_0j10 : SpanFeatureComponent (atomOwner ⟨11440,by decide⟩) 139 (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) (⟨233973419,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11440_valid endpointValue11441_valid endpointPass11440_10
theorem atomReplay11440 : Numerics.SpanFeatureBounds (atomOwner ⟨11440,by decide⟩) (atomSpan ⟨11440,by decide⟩) (atomLeft ⟨11440,by decide⟩) (atomRight ⟨11440,by decide⟩) := by
  have hs : atomSpan ⟨11440,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11440,by decide⟩ = (⟨3948246323,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11440,by decide⟩ = (⟨233973419,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11440_0_0j0
  · exact n11440_0_0j1
  · exact n11440_0_0j2
  · exact n11440_0_0j3
  · exact n11440_0_0j4
  · exact n11440_0_0j5
  · exact n11440_0_0j6
  · exact n11440_0_0j7
  · exact n11440_0_0j8
  · exact n11440_0_0j9
  · exact n11440_0_0j10
private theorem n11441_0_0j0 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t0
private theorem n11441_0_0j1 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t1
private theorem n11441_0_0j2 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t2
private theorem n11441_0_0j3 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t3
private theorem n11441_0_0j5 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t5
private theorem n11441_0_0j6 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11441_0_0v (fun _ => activeSpan139) n11441_0_0t6
private theorem n11441_0_0j7 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t7
private theorem n11441_0_0j8 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t8
private theorem n11441_0_0j9 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11441_0_0v (by simp) n11441_0_0t9
private theorem n11441_0_0j4 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11441_valid endpointValue11442_valid endpointPass11441_4
private theorem n11441_0_0j10 : SpanFeatureComponent (atomOwner ⟨11441,by decide⟩) 139 (⟨233973419,335544320,by decide,by decide⟩ : ℚ) (⟨493544573,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11441_valid endpointValue11442_valid endpointPass11441_10
theorem atomReplay11441 : Numerics.SpanFeatureBounds (atomOwner ⟨11441,by decide⟩) (atomSpan ⟨11441,by decide⟩) (atomLeft ⟨11441,by decide⟩) (atomRight ⟨11441,by decide⟩) := by
  have hs : atomSpan ⟨11441,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11441,by decide⟩ = (⟨233973419,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11441,by decide⟩ = (⟨493544573,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11441_0_0j0
  · exact n11441_0_0j1
  · exact n11441_0_0j2
  · exact n11441_0_0j3
  · exact n11441_0_0j4
  · exact n11441_0_0j5
  · exact n11441_0_0j6
  · exact n11441_0_0j7
  · exact n11441_0_0j8
  · exact n11441_0_0j9
  · exact n11441_0_0j10
private theorem n11442_0_0j0 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t0
private theorem n11442_0_0j1 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t1
private theorem n11442_0_0j2 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t2
private theorem n11442_0_0j3 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t3
private theorem n11442_0_0j5 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t5
private theorem n11442_0_0j6 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11442_0_0v (fun _ => activeSpan139) n11442_0_0t6
private theorem n11442_0_0j7 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t7
private theorem n11442_0_0j8 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t8
private theorem n11442_0_0j9 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11442_0_0v (by simp) n11442_0_0t9
private theorem n11442_0_0j4 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11442_valid endpointValue11443_valid endpointPass11442_4
private theorem n11442_0_0j10 : SpanFeatureComponent (atomOwner ⟨11442,by decide⟩) 139 (⟨493544573,707788800,by decide,by decide⟩ : ℚ) (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11442_valid endpointValue11443_valid endpointPass11442_10
theorem atomReplay11442 : Numerics.SpanFeatureBounds (atomOwner ⟨11442,by decide⟩) (atomSpan ⟨11442,by decide⟩) (atomLeft ⟨11442,by decide⟩) (atomRight ⟨11442,by decide⟩) := by
  have hs : atomSpan ⟨11442,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11442,by decide⟩ = (⟨493544573,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11442,by decide⟩ = (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11442_0_0j0
  · exact n11442_0_0j1
  · exact n11442_0_0j2
  · exact n11442_0_0j3
  · exact n11442_0_0j4
  · exact n11442_0_0j5
  · exact n11442_0_0j6
  · exact n11442_0_0j7
  · exact n11442_0_0j8
  · exact n11442_0_0j9
  · exact n11442_0_0j10
private theorem n11443_0_0j0 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t0
private theorem n11443_0_0j1 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t1
private theorem n11443_0_0j2 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t2
private theorem n11443_0_0j3 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t3
private theorem n11443_0_0j5 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t5
private theorem n11443_0_0j6 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11443_0_0v (fun _ => activeSpan139) n11443_0_0t6
private theorem n11443_0_0j7 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t7
private theorem n11443_0_0j8 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t8
private theorem n11443_0_0j9 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11443_0_0v (by simp) n11443_0_0t9
private theorem n11443_0_0j4 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11443_valid endpointValue11444_valid endpointPass11443_4
private theorem n11443_0_0j10 : SpanFeatureComponent (atomOwner ⟨11443,by decide⟩) 139 (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) (⟨29247903,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11443_valid endpointValue11444_valid endpointPass11443_10
theorem atomReplay11443 : Numerics.SpanFeatureBounds (atomOwner ⟨11443,by decide⟩) (atomSpan ⟨11443,by decide⟩) (atomLeft ⟨11443,by decide⟩) (atomRight ⟨11443,by decide⟩) := by
  have hs : atomSpan ⟨11443,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11443,by decide⟩ = (⟨31587293899,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11443,by decide⟩ = (⟨29247903,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11443_0_0j0
  · exact n11443_0_0j1
  · exact n11443_0_0j2
  · exact n11443_0_0j3
  · exact n11443_0_0j4
  · exact n11443_0_0j5
  · exact n11443_0_0j6
  · exact n11443_0_0j7
  · exact n11443_0_0j8
  · exact n11443_0_0j9
  · exact n11443_0_0j10
private theorem n11444_0_0j0 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t0
private theorem n11444_0_0j1 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t1
private theorem n11444_0_0j2 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t2
private theorem n11444_0_0j3 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t3
private theorem n11444_0_0j5 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t5
private theorem n11444_0_0j6 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11444_0_0v (fun _ => activeSpan139) n11444_0_0t6
private theorem n11444_0_0j7 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t7
private theorem n11444_0_0j8 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t8
private theorem n11444_0_0j9 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11444_0_0v (by simp) n11444_0_0t9
private theorem n11444_0_0j4 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11444_valid endpointValue11445_valid endpointPass11444_4
private theorem n11444_0_0j10 : SpanFeatureComponent (atomOwner ⟨11444,by decide⟩) 139 (⟨29247903,41943040,by decide,by decide⟩ : ℚ) (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11444_valid endpointValue11445_valid endpointPass11444_10
theorem atomReplay11444 : Numerics.SpanFeatureBounds (atomOwner ⟨11444,by decide⟩) (atomSpan ⟨11444,by decide⟩) (atomLeft ⟨11444,by decide⟩) (atomRight ⟨11444,by decide⟩) := by
  have hs : atomSpan ⟨11444,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11444,by decide⟩ = (⟨29247903,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11444,by decide⟩ = (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11444_0_0j0
  · exact n11444_0_0j1
  · exact n11444_0_0j2
  · exact n11444_0_0j3
  · exact n11444_0_0j4
  · exact n11444_0_0j5
  · exact n11444_0_0j6
  · exact n11444_0_0j7
  · exact n11444_0_0j8
  · exact n11444_0_0j9
  · exact n11444_0_0j10
private theorem n11445_0_0j0 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t0
private theorem n11445_0_0j1 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t1
private theorem n11445_0_0j2 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t2
private theorem n11445_0_0j3 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t3
private theorem n11445_0_0j5 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t5
private theorem n11445_0_0j6 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11445_0_0v (fun _ => activeSpan139) n11445_0_0t6
private theorem n11445_0_0j7 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t7
private theorem n11445_0_0j8 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t8
private theorem n11445_0_0j9 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11445_0_0v (by simp) n11445_0_0t9
private theorem n11445_0_0j4 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11445_valid endpointValue11446_valid endpointPass11445_4
private theorem n11445_0_0j10 : SpanFeatureComponent (atomOwner ⟨11445,by decide⟩) 139 (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) (⟨1542413,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11445_valid endpointValue11446_valid endpointPass11445_10
theorem atomReplay11445 : Numerics.SpanFeatureBounds (atomOwner ⟨11445,by decide⟩) (atomSpan ⟨11445,by decide⟩) (atomLeft ⟨11445,by decide⟩) (atomRight ⟨11445,by decide⟩) := by
  have hs : atomSpan ⟨11445,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11445,by decide⟩ = (⟨31588176689,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11445,by decide⟩ = (⟨1542413,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11445_0_0j0
  · exact n11445_0_0j1
  · exact n11445_0_0j2
  · exact n11445_0_0j3
  · exact n11445_0_0j4
  · exact n11445_0_0j5
  · exact n11445_0_0j6
  · exact n11445_0_0j7
  · exact n11445_0_0j8
  · exact n11445_0_0j9
  · exact n11445_0_0j10
private theorem n11446_0_0j0 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t0
private theorem n11446_0_0j1 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t1
private theorem n11446_0_0j2 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t2
private theorem n11446_0_0j3 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t3
private theorem n11446_0_0j5 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t5
private theorem n11446_0_0j6 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11446_0_0v (fun _ => activeSpan139) n11446_0_0t6
private theorem n11446_0_0j7 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t7
private theorem n11446_0_0j8 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t8
private theorem n11446_0_0j9 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11446_0_0v (by simp) n11446_0_0t9
private theorem n11446_0_0j4 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11446_valid endpointValue11447_valid endpointPass11446_4
private theorem n11446_0_0j10 : SpanFeatureComponent (atomOwner ⟨11446,by decide⟩) 139 (⟨1542413,2211840,by decide,by decide⟩ : ℚ) (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11446_valid endpointValue11447_valid endpointPass11446_10
theorem atomReplay11446 : Numerics.SpanFeatureBounds (atomOwner ⟨11446,by decide⟩) (atomSpan ⟨11446,by decide⟩) (atomLeft ⟨11446,by decide⟩) (atomRight ⟨11446,by decide⟩) := by
  have hs : atomSpan ⟨11446,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11446,by decide⟩ = (⟨1542413,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11446,by decide⟩ = (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11446_0_0j0
  · exact n11446_0_0j1
  · exact n11446_0_0j2
  · exact n11446_0_0j3
  · exact n11446_0_0j4
  · exact n11446_0_0j5
  · exact n11446_0_0j6
  · exact n11446_0_0j7
  · exact n11446_0_0j8
  · exact n11446_0_0j9
  · exact n11446_0_0j10
private theorem n11447_0_0j0 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t0
private theorem n11447_0_0j1 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t1
private theorem n11447_0_0j2 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t2
private theorem n11447_0_0j3 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t3
private theorem n11447_0_0j5 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t5
private theorem n11447_0_0j6 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11447_0_0v (fun _ => activeSpan139) n11447_0_0t6
private theorem n11447_0_0j7 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t7
private theorem n11447_0_0j8 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t8
private theorem n11447_0_0j9 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11447_0_0v (by simp) n11447_0_0t9
private theorem n11447_0_0j4 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11447_valid endpointValue11448_valid endpointPass11447_4
private theorem n11447_0_0j10 : SpanFeatureComponent (atomOwner ⟨11447,by decide⟩) 139 (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11447_valid endpointValue11448_valid endpointPass11447_10
theorem atomReplay11447 : Numerics.SpanFeatureBounds (atomOwner ⟨11447,by decide⟩) (atomSpan ⟨11447,by decide⟩) (atomLeft ⟨11447,by decide⟩) (atomRight ⟨11447,by decide⟩) := by
  have hs : atomSpan ⟨11447,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11447,by decide⟩ = (⟨1169965181,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11447,by decide⟩ = (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11447_0_0j0
  · exact n11447_0_0j1
  · exact n11447_0_0j2
  · exact n11447_0_0j3
  · exact n11447_0_0j4
  · exact n11447_0_0j5
  · exact n11447_0_0j6
  · exact n11447_0_0j7
  · exact n11447_0_0j8
  · exact n11447_0_0j9
  · exact n11447_0_0j10
private theorem n11448_0_0j0 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t0
private theorem n11448_0_0j1 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t1
private theorem n11448_0_0j2 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t2
private theorem n11448_0_0j3 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t3
private theorem n11448_0_0j5 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t5
private theorem n11448_0_0j6 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11448_0_0v (fun _ => activeSpan139) n11448_0_0t6
private theorem n11448_0_0j7 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t7
private theorem n11448_0_0j8 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t8
private theorem n11448_0_0j9 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11448_0_0v (by simp) n11448_0_0t9
private theorem n11448_0_0j4 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11448_valid endpointValue11449_valid endpointPass11448_4
private theorem n11448_0_0j10 : SpanFeatureComponent (atomOwner ⟨11448,by decide⟩) 139 (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11448_valid endpointValue11449_valid endpointPass11448_10
theorem atomReplay11448 : Numerics.SpanFeatureBounds (atomOwner ⟨11448,by decide⟩) (atomSpan ⟨11448,by decide⟩) (atomLeft ⟨11448,by decide⟩) (atomRight ⟨11448,by decide⟩) := by
  have hs : atomSpan ⟨11448,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11448,by decide⟩ = (⟨3948687703,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11448,by decide⟩ = (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11448_0_0j0
  · exact n11448_0_0j1
  · exact n11448_0_0j2
  · exact n11448_0_0j3
  · exact n11448_0_0j4
  · exact n11448_0_0j5
  · exact n11448_0_0j6
  · exact n11448_0_0j7
  · exact n11448_0_0j8
  · exact n11448_0_0j9
  · exact n11448_0_0j10
private theorem n11449_0_0j0 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t0
private theorem n11449_0_0j1 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t1
private theorem n11449_0_0j2 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t2
private theorem n11449_0_0j3 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t3
private theorem n11449_0_0j5 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t5
private theorem n11449_0_0j6 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11449_0_0v (fun _ => activeSpan139) n11449_0_0t6
private theorem n11449_0_0j7 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t7
private theorem n11449_0_0j8 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t8
private theorem n11449_0_0j9 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11449_0_0v (by simp) n11449_0_0t9
private theorem n11449_0_0j4 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11449_valid endpointValue11450_valid endpointPass11449_4
private theorem n11449_0_0j10 : SpanFeatureComponent (atomOwner ⟨11449,by decide⟩) 139 (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) (⟨18281473,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11449_valid endpointValue11450_valid endpointPass11449_10
theorem atomReplay11449 : Numerics.SpanFeatureBounds (atomOwner ⟨11449,by decide⟩) (atomSpan ⟨11449,by decide⟩) (atomLeft ⟨11449,by decide⟩) (atomRight ⟨11449,by decide⟩) := by
  have hs : atomSpan ⟨11449,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11449,by decide⟩ = (⟨6317988689,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11449,by decide⟩ = (⟨18281473,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11449_0_0j0
  · exact n11449_0_0j1
  · exact n11449_0_0j2
  · exact n11449_0_0j3
  · exact n11449_0_0j4
  · exact n11449_0_0j5
  · exact n11449_0_0j6
  · exact n11449_0_0j7
  · exact n11449_0_0j8
  · exact n11449_0_0j9
  · exact n11449_0_0j10
private theorem n11450_0_0j0 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t0
private theorem n11450_0_0j1 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t1
private theorem n11450_0_0j2 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t2
private theorem n11450_0_0j3 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t3
private theorem n11450_0_0j5 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t5
private theorem n11450_0_0j6 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11450_0_0v (fun _ => activeSpan139) n11450_0_0t6
private theorem n11450_0_0j7 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t7
private theorem n11450_0_0j8 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t8
private theorem n11450_0_0j9 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11450_0_0v (by simp) n11450_0_0t9
private theorem n11450_0_0j4 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11450_valid endpointValue11451_valid endpointPass11450_4
private theorem n11450_0_0j10 : SpanFeatureComponent (atomOwner ⟨11450,by decide⟩) 139 (⟨18281473,26214400,by decide,by decide⟩ : ℚ) (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11450_valid endpointValue11451_valid endpointPass11450_10
theorem atomReplay11450 : Numerics.SpanFeatureBounds (atomOwner ⟨11450,by decide⟩) (atomSpan ⟨11450,by decide⟩) (atomLeft ⟨11450,by decide⟩) (atomRight ⟨11450,by decide⟩) := by
  have hs : atomSpan ⟨11450,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11450,by decide⟩ = (⟨18281473,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11450,by decide⟩ = (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11450_0_0j0
  · exact n11450_0_0j1
  · exact n11450_0_0j2
  · exact n11450_0_0j3
  · exact n11450_0_0j4
  · exact n11450_0_0j5
  · exact n11450_0_0j6
  · exact n11450_0_0j7
  · exact n11450_0_0j8
  · exact n11450_0_0j9
  · exact n11450_0_0j10
private theorem n11451_0_0j0 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t0
private theorem n11451_0_0j1 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t1
private theorem n11451_0_0j2 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t2
private theorem n11451_0_0j3 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t3
private theorem n11451_0_0j5 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t5
private theorem n11451_0_0j6 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11451_0_0v (fun _ => activeSpan139) n11451_0_0t6
private theorem n11451_0_0j7 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t7
private theorem n11451_0_0j8 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t8
private theorem n11451_0_0j9 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11451_0_0v (by simp) n11451_0_0t9
private theorem n11451_0_0j4 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11451_valid endpointValue11452_valid endpointPass11451_4
private theorem n11451_0_0j10 : SpanFeatureComponent (atomOwner ⟨11451,by decide⟩) 139 (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11451_valid endpointValue11452_valid endpointPass11451_10
theorem atomReplay11451 : Numerics.SpanFeatureBounds (atomOwner ⟨11451,by decide⟩) (atomSpan ⟨11451,by decide⟩) (atomLeft ⟨11451,by decide⟩) (atomRight ⟨11451,by decide⟩) := by
  have hs : atomSpan ⟨11451,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11451,by decide⟩ = (⟨6318165463,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11451,by decide⟩ = (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11451_0_0j0
  · exact n11451_0_0j1
  · exact n11451_0_0j2
  · exact n11451_0_0j3
  · exact n11451_0_0j4
  · exact n11451_0_0j5
  · exact n11451_0_0j6
  · exact n11451_0_0j7
  · exact n11451_0_0j8
  · exact n11451_0_0j9
  · exact n11451_0_0j10
private theorem n11452_0_0j0 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t0
private theorem n11452_0_0j1 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t1
private theorem n11452_0_0j2 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t2
private theorem n11452_0_0j3 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t3
private theorem n11452_0_0j5 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t5
private theorem n11452_0_0j6 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11452_0_0v (fun _ => activeSpan139) n11452_0_0t6
private theorem n11452_0_0j7 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t7
private theorem n11452_0_0j8 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t8
private theorem n11452_0_0j9 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11452_0_0v (by simp) n11452_0_0t9
private theorem n11452_0_0j4 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11452_valid endpointValue11453_valid endpointPass11452_4
private theorem n11452_0_0j10 : SpanFeatureComponent (atomOwner ⟨11452,by decide⟩) 139 (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11452_valid endpointValue11453_valid endpointPass11452_10
theorem atomReplay11452 : Numerics.SpanFeatureBounds (atomOwner ⟨11452,by decide⟩) (atomSpan ⟨11452,by decide⟩) (atomLeft ⟨11452,by decide⟩) (atomRight ⟨11452,by decide⟩) := by
  have hs : atomSpan ⟨11452,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11452,by decide⟩ = (⟨3948908669,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11452,by decide⟩ = (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11452_0_0j0
  · exact n11452_0_0j1
  · exact n11452_0_0j2
  · exact n11452_0_0j3
  · exact n11452_0_0j4
  · exact n11452_0_0j5
  · exact n11452_0_0j6
  · exact n11452_0_0j7
  · exact n11452_0_0j8
  · exact n11452_0_0j9
  · exact n11452_0_0j10
private theorem n11453_0_0j0 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t0
private theorem n11453_0_0j1 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t1
private theorem n11453_0_0j2 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t2
private theorem n11453_0_0j3 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t3
private theorem n11453_0_0j5 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t5
private theorem n11453_0_0j6 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11453_0_0v (fun _ => activeSpan139) n11453_0_0t6
private theorem n11453_0_0j7 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t7
private theorem n11453_0_0j8 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t8
private theorem n11453_0_0j9 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11453_0_0v (by simp) n11453_0_0t9
private theorem n11453_0_0j4 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11453_valid endpointValue11454_valid endpointPass11453_4
private theorem n11453_0_0j10 : SpanFeatureComponent (atomOwner ⟨11453,by decide⟩) 139 (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) (⟨2468137,3538944,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11453_valid endpointValue11454_valid endpointPass11453_10
theorem atomReplay11453 : Numerics.SpanFeatureBounds (atomOwner ⟨11453,by decide⟩) (atomSpan ⟨11453,by decide⟩) (atomLeft ⟨11453,by decide⟩) (atomRight ⟨11453,by decide⟩) := by
  have hs : atomSpan ⟨11453,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11453,by decide⟩ = (⟨1170063387,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11453,by decide⟩ = (⟨2468137,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11453_0_0j0
  · exact n11453_0_0j1
  · exact n11453_0_0j2
  · exact n11453_0_0j3
  · exact n11453_0_0j4
  · exact n11453_0_0j5
  · exact n11453_0_0j6
  · exact n11453_0_0j7
  · exact n11453_0_0j8
  · exact n11453_0_0j9
  · exact n11453_0_0j10
private theorem n11454_0_0j0 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t0
private theorem n11454_0_0j1 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t1
private theorem n11454_0_0j2 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t2
private theorem n11454_0_0j3 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t3
private theorem n11454_0_0j5 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t5
private theorem n11454_0_0j6 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11454_0_0v (fun _ => activeSpan139) n11454_0_0t6
private theorem n11454_0_0j7 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t7
private theorem n11454_0_0j8 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t8
private theorem n11454_0_0j9 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11454_0_0v (by simp) n11454_0_0t9
private theorem n11454_0_0j4 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11454_valid endpointValue11455_valid endpointPass11454_4
private theorem n11454_0_0j10 : SpanFeatureComponent (atomOwner ⟨11454,by decide⟩) 139 (⟨2468137,3538944,by decide,by decide⟩ : ℚ) (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11454_valid endpointValue11455_valid endpointPass11454_10
theorem atomReplay11454 : Numerics.SpanFeatureBounds (atomOwner ⟨11454,by decide⟩) (atomSpan ⟨11454,by decide⟩) (atomLeft ⟨11454,by decide⟩) (atomRight ⟨11454,by decide⟩) := by
  have hs : atomSpan ⟨11454,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11454,by decide⟩ = (⟨2468137,3538944,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11454,by decide⟩ = (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11454_0_0j0
  · exact n11454_0_0j1
  · exact n11454_0_0j2
  · exact n11454_0_0j3
  · exact n11454_0_0j4
  · exact n11454_0_0j5
  · exact n11454_0_0j6
  · exact n11454_0_0j7
  · exact n11454_0_0j8
  · exact n11454_0_0j9
  · exact n11454_0_0j10
private theorem n11455_0_0j0 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t0
private theorem n11455_0_0j1 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t1
private theorem n11455_0_0j2 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t2
private theorem n11455_0_0j3 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t3
private theorem n11455_0_0j5 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t5
private theorem n11455_0_0j6 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes139) n11455_0_0v (fun _ => activeSpan139) n11455_0_0t6
private theorem n11455_0_0j7 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t7
private theorem n11455_0_0j8 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t8
private theorem n11455_0_0j9 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11455_0_0v (by simp) n11455_0_0t9
private theorem n11455_0_0j4 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion154.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11455_valid endpointValue11456_valid endpointPass11455_4
private theorem n11455_0_0j10 : SpanFeatureComponent (atomOwner ⟨11455,by decide⟩) 139 (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) (⟨29252813,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion307.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11455_valid endpointValue11456_valid endpointPass11455_10
theorem atomReplay11455 : Numerics.SpanFeatureBounds (atomOwner ⟨11455,by decide⟩) (atomSpan ⟨11455,by decide⟩) (atomLeft ⟨11455,by decide⟩) (atomRight ⟨11455,by decide⟩) := by
  have hs : atomSpan ⟨11455,by decide⟩ = 139 := by decide +kernel
  have hl : atomLeft ⟨11455,by decide⟩ = (⟨31592595799,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11455,by decide⟩ = (⟨29252813,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11455_0_0j0
  · exact n11455_0_0j1
  · exact n11455_0_0j2
  · exact n11455_0_0j3
  · exact n11455_0_0j4
  · exact n11455_0_0j5
  · exact n11455_0_0j6
  · exact n11455_0_0j7
  · exact n11455_0_0j8
  · exact n11455_0_0j9
  · exact n11455_0_0j10

theorem replayPart357 : CoversIndices AtomReplayed 11424 11456 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11424 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11424
  · intro h
    exact atomReplay11425
  · intro h
    exact atomReplay11426
  · intro h
    exact atomReplay11427
  · intro h
    exact atomReplay11428
  · intro h
    exact atomReplay11429
  · intro h
    exact atomReplay11430
  · intro h
    exact atomReplay11431
  · intro h
    exact atomReplay11432
  · intro h
    exact atomReplay11433
  · intro h
    exact atomReplay11434
  · intro h
    exact atomReplay11435
  · intro h
    exact atomReplay11436
  · intro h
    exact atomReplay11437
  · intro h
    exact atomReplay11438
  · intro h
    exact atomReplay11439
  · intro h
    exact atomReplay11440
  · intro h
    exact atomReplay11441
  · intro h
    exact atomReplay11442
  · intro h
    exact atomReplay11443
  · intro h
    exact atomReplay11444
  · intro h
    exact atomReplay11445
  · intro h
    exact atomReplay11446
  · intro h
    exact atomReplay11447
  · intro h
    exact atomReplay11448
  · intro h
    exact atomReplay11449
  · intro h
    exact atomReplay11450
  · intro h
    exact atomReplay11451
  · intro h
    exact atomReplay11452
  · intro h
    exact atomReplay11453
  · intro h
    exact atomReplay11454
  · intro h
    exact atomReplay11455
end Frankl.CertificateFeature
