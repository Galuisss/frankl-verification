import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part107
import Frankl.CertificateFeatureReplay.Part105
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n3424_0_0j0 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t0
private theorem n3424_0_0j1 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t1
private theorem n3424_0_0j2 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t2
private theorem n3424_0_0j3 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t3
private theorem n3424_0_0j5 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t5
private theorem n3424_0_0j6 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3424_0_0v (fun _ => activeSpan125) n3424_0_0t6
private theorem n3424_0_0j7 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t7
private theorem n3424_0_0j8 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t8
private theorem n3424_0_0j9 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3424_0_0v (by simp) n3424_0_0t9
private theorem n3424_0_0j4 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3424_valid endpointValue3425_valid endpointPass3424_4
private theorem n3424_0_0j10 : SpanFeatureComponent (atomOwner ⟨3424,by decide⟩) 125 (⟨42170569,67108864,by decide,by decide⟩ : ℚ) (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3424_valid endpointValue3425_valid endpointPass3424_10
theorem atomReplay3424 : Numerics.SpanFeatureBounds (atomOwner ⟨3424,by decide⟩) (atomSpan ⟨3424,by decide⟩) (atomLeft ⟨3424,by decide⟩) (atomRight ⟨3424,by decide⟩) := by
  have hs : atomSpan ⟨3424,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3424,by decide⟩ = (⟨42170569,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3424,by decide⟩ = (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3424_0_0j0
  · exact n3424_0_0j1
  · exact n3424_0_0j2
  · exact n3424_0_0j3
  · exact n3424_0_0j4
  · exact n3424_0_0j5
  · exact n3424_0_0j6
  · exact n3424_0_0j7
  · exact n3424_0_0j8
  · exact n3424_0_0j9
  · exact n3424_0_0j10
private theorem n3425_0_0j0 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t0
private theorem n3425_0_0j1 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t1
private theorem n3425_0_0j2 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t2
private theorem n3425_0_0j3 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t3
private theorem n3425_0_0j5 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t5
private theorem n3425_0_0j6 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3425_0_0v (fun _ => activeSpan125) n3425_0_0t6
private theorem n3425_0_0j7 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t7
private theorem n3425_0_0j8 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t8
private theorem n3425_0_0j9 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3425_0_0v (by simp) n3425_0_0t9
private theorem n3425_0_0j4 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3425_valid endpointValue3426_valid endpointPass3425_4
private theorem n3425_0_0j10 : SpanFeatureComponent (atomOwner ⟨3425,by decide⟩) 125 (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3425_valid endpointValue3426_valid endpointPass3425_10
theorem atomReplay3425 : Numerics.SpanFeatureBounds (atomOwner ⟨3425,by decide⟩) (atomSpan ⟨3425,by decide⟩) (atomLeft ⟨3425,by decide⟩) (atomRight ⟨3425,by decide⟩) := by
  have hs : atomSpan ⟨3425,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3425,by decide⟩ = (⟨3558193777,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3425,by decide⟩ = (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3425_0_0j0
  · exact n3425_0_0j1
  · exact n3425_0_0j2
  · exact n3425_0_0j3
  · exact n3425_0_0j4
  · exact n3425_0_0j5
  · exact n3425_0_0j6
  · exact n3425_0_0j7
  · exact n3425_0_0j8
  · exact n3425_0_0j9
  · exact n3425_0_0j10
private theorem n3426_0_0j0 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t0
private theorem n3426_0_0j1 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t1
private theorem n3426_0_0j2 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t2
private theorem n3426_0_0j3 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t3
private theorem n3426_0_0j5 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t5
private theorem n3426_0_0j6 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3426_0_0v (fun _ => activeSpan125) n3426_0_0t6
private theorem n3426_0_0j7 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t7
private theorem n3426_0_0j8 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t8
private theorem n3426_0_0j9 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3426_0_0v (by simp) n3426_0_0t9
private theorem n3426_0_0j4 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3426_valid endpointValue3427_valid endpointPass3426_4
private theorem n3426_0_0j10 : SpanFeatureComponent (atomOwner ⟨3426,by decide⟩) 125 (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) (⟨1287,2048,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3426_valid endpointValue3427_valid endpointPass3426_10
theorem atomReplay3426 : Numerics.SpanFeatureBounds (atomOwner ⟨3426,by decide⟩) (atomSpan ⟨3426,by decide⟩) (atomLeft ⟨3426,by decide⟩) (atomRight ⟨3426,by decide⟩) := by
  have hs : atomSpan ⟨3426,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3426,by decide⟩ = (⟨28465965793,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3426,by decide⟩ = (⟨1287,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3426_0_0j0
  · exact n3426_0_0j1
  · exact n3426_0_0j2
  · exact n3426_0_0j3
  · exact n3426_0_0j4
  · exact n3426_0_0j5
  · exact n3426_0_0j6
  · exact n3426_0_0j7
  · exact n3426_0_0j8
  · exact n3426_0_0j9
  · exact n3426_0_0j10
private theorem n3427_0_0j0 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t0
private theorem n3427_0_0j1 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t1
private theorem n3427_0_0j2 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t2
private theorem n3427_0_0j3 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t3
private theorem n3427_0_0j5 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t5
private theorem n3427_0_0j6 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3427_0_0v (fun _ => activeSpan125) n3427_0_0t6
private theorem n3427_0_0j7 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t7
private theorem n3427_0_0j8 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t8
private theorem n3427_0_0j9 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3427_0_0v (by simp) n3427_0_0t9
private theorem n3427_0_0j4 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3427_valid endpointValue3428_valid endpointPass3427_4
private theorem n3427_0_0j10 : SpanFeatureComponent (atomOwner ⟨3427,by decide⟩) 125 (⟨1287,2048,by decide,by decide⟩ : ℚ) (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3427_valid endpointValue3428_valid endpointPass3427_10
theorem atomReplay3427 : Numerics.SpanFeatureBounds (atomOwner ⟨3427,by decide⟩) (atomSpan ⟨3427,by decide⟩) (atomLeft ⟨3427,by decide⟩) (atomRight ⟨3427,by decide⟩) := by
  have hs : atomSpan ⟨3427,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3427,by decide⟩ = (⟨1287,2048,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3427,by decide⟩ = (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3427_0_0j0
  · exact n3427_0_0j1
  · exact n3427_0_0j2
  · exact n3427_0_0j3
  · exact n3427_0_0j4
  · exact n3427_0_0j5
  · exact n3427_0_0j6
  · exact n3427_0_0j7
  · exact n3427_0_0j8
  · exact n3427_0_0j9
  · exact n3427_0_0j10
private theorem n3428_0_0j0 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t0
private theorem n3428_0_0j1 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t1
private theorem n3428_0_0j2 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t2
private theorem n3428_0_0j3 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t3
private theorem n3428_0_0j5 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t5
private theorem n3428_0_0j6 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3428_0_0v (fun _ => activeSpan125) n3428_0_0t6
private theorem n3428_0_0j7 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t7
private theorem n3428_0_0j8 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t8
private theorem n3428_0_0j9 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3428_0_0v (by simp) n3428_0_0t9
private theorem n3428_0_0j4 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3428_valid endpointValue3429_valid endpointPass3428_4
private theorem n3428_0_0j10 : SpanFeatureComponent (atomOwner ⟨3428,by decide⟩) 125 (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3428_valid endpointValue3429_valid endpointPass3428_10
theorem atomReplay3428 : Numerics.SpanFeatureBounds (atomOwner ⟨3428,by decide⟩) (atomSpan ⟨3428,by decide⟩) (atomLeft ⟨3428,by decide⟩) (atomRight ⟨3428,by decide⟩) := by
  have hs : atomSpan ⟨3428,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3428,by decide⟩ = (⟨28466795231,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3428,by decide⟩ = (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3428_0_0j0
  · exact n3428_0_0j1
  · exact n3428_0_0j2
  · exact n3428_0_0j3
  · exact n3428_0_0j4
  · exact n3428_0_0j5
  · exact n3428_0_0j6
  · exact n3428_0_0j7
  · exact n3428_0_0j8
  · exact n3428_0_0j9
  · exact n3428_0_0j10
private theorem n3429_0_0j0 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t0
private theorem n3429_0_0j1 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t1
private theorem n3429_0_0j2 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t2
private theorem n3429_0_0j3 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t3
private theorem n3429_0_0j5 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t5
private theorem n3429_0_0j6 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3429_0_0v (fun _ => activeSpan125) n3429_0_0t6
private theorem n3429_0_0j7 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t7
private theorem n3429_0_0j8 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t8
private theorem n3429_0_0j9 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3429_0_0v (by simp) n3429_0_0t9
private theorem n3429_0_0j4 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3429_valid endpointValue3430_valid endpointPass3429_4
private theorem n3429_0_0j10 : SpanFeatureComponent (atomOwner ⟨3429,by decide⟩) 125 (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3429_valid endpointValue3430_valid endpointPass3429_10
theorem atomReplay3429 : Numerics.SpanFeatureBounds (atomOwner ⟨3429,by decide⟩) (atomSpan ⟨3429,by decide⟩) (atomLeft ⟨3429,by decide⟩) (atomRight ⟨3429,by decide⟩) := by
  have hs : atomSpan ⟨3429,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3429,by decide⟩ = (⟨711680227,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3429,by decide⟩ = (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3429_0_0j0
  · exact n3429_0_0j1
  · exact n3429_0_0j2
  · exact n3429_0_0j3
  · exact n3429_0_0j4
  · exact n3429_0_0j5
  · exact n3429_0_0j6
  · exact n3429_0_0j7
  · exact n3429_0_0j8
  · exact n3429_0_0j9
  · exact n3429_0_0j10
private theorem n3430_0_0j0 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t0
private theorem n3430_0_0j1 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t1
private theorem n3430_0_0j2 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t2
private theorem n3430_0_0j3 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t3
private theorem n3430_0_0j5 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t5
private theorem n3430_0_0j6 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3430_0_0v (fun _ => activeSpan125) n3430_0_0t6
private theorem n3430_0_0j7 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t7
private theorem n3430_0_0j8 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t8
private theorem n3430_0_0j9 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3430_0_0v (by simp) n3430_0_0t9
private theorem n3430_0_0j4 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3430_valid endpointValue3431_valid endpointPass3430_4
private theorem n3430_0_0j10 : SpanFeatureComponent (atomOwner ⟨3430,by decide⟩) 125 (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) (⟨444813047,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3430_valid endpointValue3431_valid endpointPass3430_10
theorem atomReplay3430 : Numerics.SpanFeatureBounds (atomOwner ⟨3430,by decide⟩) (atomSpan ⟨3430,by decide⟩) (atomLeft ⟨3430,by decide⟩) (atomRight ⟨3430,by decide⟩) := by
  have hs : atomSpan ⟨3430,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3430,by decide⟩ = (⟨1054356383,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3430,by decide⟩ = (⟨444813047,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3430_0_0j0
  · exact n3430_0_0j1
  · exact n3430_0_0j2
  · exact n3430_0_0j3
  · exact n3430_0_0j4
  · exact n3430_0_0j5
  · exact n3430_0_0j6
  · exact n3430_0_0j7
  · exact n3430_0_0j8
  · exact n3430_0_0j9
  · exact n3430_0_0j10
private theorem n3431_0_0j0 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t0
private theorem n3431_0_0j1 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t1
private theorem n3431_0_0j2 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t2
private theorem n3431_0_0j3 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t3
private theorem n3431_0_0j5 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t5
private theorem n3431_0_0j6 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3431_0_0v (fun _ => activeSpan125) n3431_0_0t6
private theorem n3431_0_0j7 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t7
private theorem n3431_0_0j8 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t8
private theorem n3431_0_0j9 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3431_0_0v (by simp) n3431_0_0t9
private theorem n3431_0_0j4 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3431_valid endpointValue3432_valid endpointPass3431_4
private theorem n3431_0_0j10 : SpanFeatureComponent (atomOwner ⟨3431,by decide⟩) 125 (⟨444813047,707788800,by decide,by decide⟩ : ℚ) (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3431_valid endpointValue3432_valid endpointPass3431_10
theorem atomReplay3431 : Numerics.SpanFeatureBounds (atomOwner ⟨3431,by decide⟩) (atomSpan ⟨3431,by decide⟩) (atomLeft ⟨3431,by decide⟩) (atomRight ⟨3431,by decide⟩) := by
  have hs : atomSpan ⟨3431,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3431,by decide⟩ = (⟨444813047,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3431,by decide⟩ = (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3431_0_0j0
  · exact n3431_0_0j1
  · exact n3431_0_0j2
  · exact n3431_0_0j3
  · exact n3431_0_0j4
  · exact n3431_0_0j5
  · exact n3431_0_0j6
  · exact n3431_0_0j7
  · exact n3431_0_0j8
  · exact n3431_0_0j9
  · exact n3431_0_0j10
private theorem n3432_0_0j0 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t0
private theorem n3432_0_0j1 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t1
private theorem n3432_0_0j2 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t2
private theorem n3432_0_0j3 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t3
private theorem n3432_0_0j5 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t5
private theorem n3432_0_0j6 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3432_0_0v (fun _ => activeSpan125) n3432_0_0t6
private theorem n3432_0_0j7 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t7
private theorem n3432_0_0j8 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t8
private theorem n3432_0_0j9 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3432_0_0v (by simp) n3432_0_0t9
private theorem n3432_0_0j4 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3432_valid endpointValue3433_valid endpointPass3432_4
private theorem n3432_0_0j10 : SpanFeatureComponent (atomOwner ⟨3432,by decide⟩) 125 (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) (⟨131800271,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3432_valid endpointValue3433_valid endpointPass3432_10
theorem atomReplay3432 : Numerics.SpanFeatureBounds (atomOwner ⟨3432,by decide⟩) (atomSpan ⟨3432,by decide⟩) (atomLeft ⟨3432,by decide⟩) (atomRight ⟨3432,by decide⟩) := by
  have hs : atomSpan ⟨3432,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3432,by decide⟩ = (⟨1138737883,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3432,by decide⟩ = (⟨131800271,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3432_0_0j0
  · exact n3432_0_0j1
  · exact n3432_0_0j2
  · exact n3432_0_0j3
  · exact n3432_0_0j4
  · exact n3432_0_0j5
  · exact n3432_0_0j6
  · exact n3432_0_0j7
  · exact n3432_0_0j8
  · exact n3432_0_0j9
  · exact n3432_0_0j10
private theorem n3433_0_0j0 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t0
private theorem n3433_0_0j1 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t1
private theorem n3433_0_0j2 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t2
private theorem n3433_0_0j3 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t3
private theorem n3433_0_0j5 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t5
private theorem n3433_0_0j6 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3433_0_0v (fun _ => activeSpan125) n3433_0_0t6
private theorem n3433_0_0j7 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t7
private theorem n3433_0_0j8 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t8
private theorem n3433_0_0j9 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3433_0_0v (by simp) n3433_0_0t9
private theorem n3433_0_0j4 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3433_valid endpointValue3434_valid endpointPass3433_4
private theorem n3433_0_0j10 : SpanFeatureComponent (atomOwner ⟨3433,by decide⟩) 125 (⟨131800271,209715200,by decide,by decide⟩ : ℚ) (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3433_valid endpointValue3434_valid endpointPass3433_10
theorem atomReplay3433 : Numerics.SpanFeatureBounds (atomOwner ⟨3433,by decide⟩) (atomSpan ⟨3433,by decide⟩) (atomLeft ⟨3433,by decide⟩) (atomRight ⟨3433,by decide⟩) := by
  have hs : atomSpan ⟨3433,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3433,by decide⟩ = (⟨131800271,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3433,by decide⟩ = (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3433_0_0j0
  · exact n3433_0_0j1
  · exact n3433_0_0j2
  · exact n3433_0_0j3
  · exact n3433_0_0j4
  · exact n3433_0_0j5
  · exact n3433_0_0j6
  · exact n3433_0_0j7
  · exact n3433_0_0j8
  · exact n3433_0_0j9
  · exact n3433_0_0j10
private theorem n3434_0_0j0 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t0
private theorem n3434_0_0j1 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t1
private theorem n3434_0_0j2 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t2
private theorem n3434_0_0j3 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t3
private theorem n3434_0_0j5 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t5
private theorem n3434_0_0j6 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3434_0_0v (fun _ => activeSpan125) n3434_0_0t6
private theorem n3434_0_0j7 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t7
private theorem n3434_0_0j8 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t8
private theorem n3434_0_0j9 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3434_0_0v (by simp) n3434_0_0t9
private theorem n3434_0_0j4 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3434_valid endpointValue3435_valid endpointPass3434_4
private theorem n3434_0_0j10 : SpanFeatureComponent (atomOwner ⟨3434,by decide⟩) 125 (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) (⟨55604843,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3434_valid endpointValue3435_valid endpointPass3434_10
theorem atomReplay3434 : Numerics.SpanFeatureBounds (atomOwner ⟨3434,by decide⟩) (atomSpan ⟨3434,by decide⟩) (atomLeft ⟨3434,by decide⟩) (atomRight ⟨3434,by decide⟩) := by
  have hs : atomSpan ⟨3434,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3434,by decide⟩ = (⟨5693853877,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3434,by decide⟩ = (⟨55604843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3434_0_0j0
  · exact n3434_0_0j1
  · exact n3434_0_0j2
  · exact n3434_0_0j3
  · exact n3434_0_0j4
  · exact n3434_0_0j5
  · exact n3434_0_0j6
  · exact n3434_0_0j7
  · exact n3434_0_0j8
  · exact n3434_0_0j9
  · exact n3434_0_0j10
private theorem n3435_0_0j0 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t0
private theorem n3435_0_0j1 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t1
private theorem n3435_0_0j2 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t2
private theorem n3435_0_0j3 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t3
private theorem n3435_0_0j5 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t5
private theorem n3435_0_0j6 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3435_0_0v (fun _ => activeSpan125) n3435_0_0t6
private theorem n3435_0_0j7 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t7
private theorem n3435_0_0j8 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t8
private theorem n3435_0_0j9 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3435_0_0v (by simp) n3435_0_0t9
private theorem n3435_0_0j4 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3435_valid endpointValue3436_valid endpointPass3435_4
private theorem n3435_0_0j10 : SpanFeatureComponent (atomOwner ⟨3435,by decide⟩) 125 (⟨55604843,88473600,by decide,by decide⟩ : ℚ) (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3435_valid endpointValue3436_valid endpointPass3435_10
theorem atomReplay3435 : Numerics.SpanFeatureBounds (atomOwner ⟨3435,by decide⟩) (atomSpan ⟨3435,by decide⟩) (atomLeft ⟨3435,by decide⟩) (atomRight ⟨3435,by decide⟩) := by
  have hs : atomSpan ⟨3435,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3435,by decide⟩ = (⟨55604843,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3435,by decide⟩ = (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3435_0_0j0
  · exact n3435_0_0j1
  · exact n3435_0_0j2
  · exact n3435_0_0j3
  · exact n3435_0_0j4
  · exact n3435_0_0j5
  · exact n3435_0_0j6
  · exact n3435_0_0j7
  · exact n3435_0_0j8
  · exact n3435_0_0j9
  · exact n3435_0_0j10
private theorem n3436_0_0j0 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t0
private theorem n3436_0_0j1 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t1
private theorem n3436_0_0j2 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t2
private theorem n3436_0_0j3 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t3
private theorem n3436_0_0j5 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t5
private theorem n3436_0_0j6 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3436_0_0v (fun _ => activeSpan125) n3436_0_0t6
private theorem n3436_0_0j7 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t7
private theorem n3436_0_0j8 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t8
private theorem n3436_0_0j9 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3436_0_0v (by simp) n3436_0_0t9
private theorem n3436_0_0j4 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3436_valid endpointValue3437_valid endpointPass3436_4
private theorem n3436_0_0j10 : SpanFeatureComponent (atomOwner ⟨3436,by decide⟩) 125 (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) (⟨142352491,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3436_valid endpointValue3437_valid endpointPass3436_10
theorem atomReplay3436 : Numerics.SpanFeatureBounds (atomOwner ⟨3436,by decide⟩) (atomSpan ⟨3436,by decide⟩) (atomLeft ⟨3436,by decide⟩) (atomRight ⟨3436,by decide⟩) := by
  have hs : atomSpan ⟨3436,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3436,by decide⟩ = (⟨1054447749,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3436,by decide⟩ = (⟨142352491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3436_0_0j0
  · exact n3436_0_0j1
  · exact n3436_0_0j2
  · exact n3436_0_0j3
  · exact n3436_0_0j4
  · exact n3436_0_0j5
  · exact n3436_0_0j6
  · exact n3436_0_0j7
  · exact n3436_0_0j8
  · exact n3436_0_0j9
  · exact n3436_0_0j10
private theorem n3437_0_0j0 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t0
private theorem n3437_0_0j1 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t1
private theorem n3437_0_0j2 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t2
private theorem n3437_0_0j3 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t3
private theorem n3437_0_0j5 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t5
private theorem n3437_0_0j6 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3437_0_0v (fun _ => activeSpan125) n3437_0_0t6
private theorem n3437_0_0j7 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t7
private theorem n3437_0_0j8 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t8
private theorem n3437_0_0j9 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3437_0_0v (by simp) n3437_0_0t9
private theorem n3437_0_0j4 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3437_valid endpointValue3438_valid endpointPass3437_4
private theorem n3437_0_0j10 : SpanFeatureComponent (atomOwner ⟨3437,by decide⟩) 125 (⟨142352491,226492416,by decide,by decide⟩ : ℚ) (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3437_valid endpointValue3438_valid endpointPass3437_10
theorem atomReplay3437 : Numerics.SpanFeatureBounds (atomOwner ⟨3437,by decide⟩) (atomSpan ⟨3437,by decide⟩) (atomLeft ⟨3437,by decide⟩) (atomRight ⟨3437,by decide⟩) := by
  have hs : atomSpan ⟨3437,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3437,by decide⟩ = (⟨142352491,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3437,by decide⟩ = (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3437_0_0j0
  · exact n3437_0_0j1
  · exact n3437_0_0j2
  · exact n3437_0_0j3
  · exact n3437_0_0j4
  · exact n3437_0_0j5
  · exact n3437_0_0j6
  · exact n3437_0_0j7
  · exact n3437_0_0j8
  · exact n3437_0_0j9
  · exact n3437_0_0j10
private theorem n3438_0_0j0 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t0
private theorem n3438_0_0j1 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t1
private theorem n3438_0_0j2 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t2
private theorem n3438_0_0j3 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t3
private theorem n3438_0_0j5 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t5
private theorem n3438_0_0j6 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3438_0_0v (fun _ => activeSpan125) n3438_0_0t6
private theorem n3438_0_0j7 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t7
private theorem n3438_0_0j8 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t8
private theorem n3438_0_0j9 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3438_0_0v (by simp) n3438_0_0t9
private theorem n3438_0_0j4 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3438_valid endpointValue3439_valid endpointPass3438_4
private theorem n3438_0_0j10 : SpanFeatureComponent (atomOwner ⟨3438,by decide⟩) 125 (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) (⟨3295291,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3438_valid endpointValue3439_valid endpointPass3438_10
theorem atomReplay3438 : Numerics.SpanFeatureBounds (atomOwner ⟨3438,by decide⟩) (atomSpan ⟨3438,by decide⟩) (atomLeft ⟨3438,by decide⟩) (atomRight ⟨3438,by decide⟩) := by
  have hs : atomSpan ⟨3438,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3438,by decide⟩ = (⟨28470906541,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3438,by decide⟩ = (⟨3295291,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3438_0_0j0
  · exact n3438_0_0j1
  · exact n3438_0_0j2
  · exact n3438_0_0j3
  · exact n3438_0_0j4
  · exact n3438_0_0j5
  · exact n3438_0_0j6
  · exact n3438_0_0j7
  · exact n3438_0_0j8
  · exact n3438_0_0j9
  · exact n3438_0_0j10
private theorem n3439_0_0j0 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t0
private theorem n3439_0_0j1 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t1
private theorem n3439_0_0j2 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t2
private theorem n3439_0_0j3 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t3
private theorem n3439_0_0j5 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t5
private theorem n3439_0_0j6 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3439_0_0v (fun _ => activeSpan125) n3439_0_0t6
private theorem n3439_0_0j7 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t7
private theorem n3439_0_0j8 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t8
private theorem n3439_0_0j9 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3439_0_0v (by simp) n3439_0_0t9
private theorem n3439_0_0j4 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3439_valid endpointValue3440_valid endpointPass3439_4
private theorem n3439_0_0j10 : SpanFeatureComponent (atomOwner ⟨3439,by decide⟩) 125 (⟨3295291,5242880,by decide,by decide⟩ : ℚ) (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3439_valid endpointValue3440_valid endpointPass3439_10
theorem atomReplay3439 : Numerics.SpanFeatureBounds (atomOwner ⟨3439,by decide⟩) (atomSpan ⟨3439,by decide⟩) (atomLeft ⟨3439,by decide⟩) (atomRight ⟨3439,by decide⟩) := by
  have hs : atomSpan ⟨3439,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3439,by decide⟩ = (⟨3295291,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3439,by decide⟩ = (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3439_0_0j0
  · exact n3439_0_0j1
  · exact n3439_0_0j2
  · exact n3439_0_0j3
  · exact n3439_0_0j4
  · exact n3439_0_0j5
  · exact n3439_0_0j6
  · exact n3439_0_0j7
  · exact n3439_0_0j8
  · exact n3439_0_0j9
  · exact n3439_0_0j10
private theorem n3440_0_0j0 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t0
private theorem n3440_0_0j1 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t1
private theorem n3440_0_0j2 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t2
private theorem n3440_0_0j3 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t3
private theorem n3440_0_0j5 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t5
private theorem n3440_0_0j6 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3440_0_0v (fun _ => activeSpan125) n3440_0_0t6
private theorem n3440_0_0j7 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t7
private theorem n3440_0_0j8 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t8
private theorem n3440_0_0j9 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3440_0_0v (by simp) n3440_0_0t9
private theorem n3440_0_0j4 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3440_valid endpointValue3441_valid endpointPass3440_4
private theorem n3440_0_0j10 : SpanFeatureComponent (atomOwner ⟨3440,by decide⟩) 125 (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3440_valid endpointValue3441_valid endpointPass3440_10
theorem atomReplay3440 : Numerics.SpanFeatureBounds (atomOwner ⟨3440,by decide⟩) (atomSpan ⟨3440,by decide⟩) (atomLeft ⟨3440,by decide⟩) (atomRight ⟨3440,by decide⟩) := by
  have hs : atomSpan ⟨3440,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3440,by decide⟩ = (⟨28471721291,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3440,by decide⟩ = (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3440_0_0j0
  · exact n3440_0_0j1
  · exact n3440_0_0j2
  · exact n3440_0_0j3
  · exact n3440_0_0j4
  · exact n3440_0_0j5
  · exact n3440_0_0j6
  · exact n3440_0_0j7
  · exact n3440_0_0j8
  · exact n3440_0_0j9
  · exact n3440_0_0j10
private theorem n3441_0_0j0 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t0
private theorem n3441_0_0j1 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t1
private theorem n3441_0_0j2 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t2
private theorem n3441_0_0j3 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t3
private theorem n3441_0_0j5 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t5
private theorem n3441_0_0j6 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3441_0_0v (fun _ => activeSpan125) n3441_0_0t6
private theorem n3441_0_0j7 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t7
private theorem n3441_0_0j8 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t8
private theorem n3441_0_0j9 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3441_0_0v (by simp) n3441_0_0t9
private theorem n3441_0_0j4 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3441_valid endpointValue3442_valid endpointPass3441_4
private theorem n3441_0_0j10 : SpanFeatureComponent (atomOwner ⟨3441,by decide⟩) 125 (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) (⟨42181531,67108864,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3441_valid endpointValue3442_valid endpointPass3441_10
theorem atomReplay3441 : Numerics.SpanFeatureBounds (atomOwner ⟨3441,by decide⟩) (atomSpan ⟨3441,by decide⟩) (atomLeft ⟨3441,by decide⟩) (atomRight ⟨3441,by decide⟩) := by
  have hs : atomSpan ⟨3441,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3441,by decide⟩ = (⟨3559015961,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3441,by decide⟩ = (⟨42181531,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3441_0_0j0
  · exact n3441_0_0j1
  · exact n3441_0_0j2
  · exact n3441_0_0j3
  · exact n3441_0_0j4
  · exact n3441_0_0j5
  · exact n3441_0_0j6
  · exact n3441_0_0j7
  · exact n3441_0_0j8
  · exact n3441_0_0j9
  · exact n3441_0_0j10
private theorem n3442_0_0j0 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t0
private theorem n3442_0_0j1 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t1
private theorem n3442_0_0j2 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t2
private theorem n3442_0_0j3 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t3
private theorem n3442_0_0j5 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t5
private theorem n3442_0_0j6 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3442_0_0v (fun _ => activeSpan125) n3442_0_0t6
private theorem n3442_0_0j7 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t7
private theorem n3442_0_0j8 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t8
private theorem n3442_0_0j9 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3442_0_0v (by simp) n3442_0_0t9
private theorem n3442_0_0j4 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3442_valid endpointValue3443_valid endpointPass3442_4
private theorem n3442_0_0j10 : SpanFeatureComponent (atomOwner ⟨3442,by decide⟩) 125 (⟨42181531,67108864,by decide,by decide⟩ : ℚ) (⟨6951401,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3442_valid endpointValue3443_valid endpointPass3442_10
theorem atomReplay3442 : Numerics.SpanFeatureBounds (atomOwner ⟨3442,by decide⟩) (atomSpan ⟨3442,by decide⟩) (atomLeft ⟨3442,by decide⟩) (atomRight ⟨3442,by decide⟩) := by
  have hs : atomSpan ⟨3442,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3442,by decide⟩ = (⟨42181531,67108864,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3442,by decide⟩ = (⟨6951401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3442_0_0j0
  · exact n3442_0_0j1
  · exact n3442_0_0j2
  · exact n3442_0_0j3
  · exact n3442_0_0j4
  · exact n3442_0_0j5
  · exact n3442_0_0j6
  · exact n3442_0_0j7
  · exact n3442_0_0j8
  · exact n3442_0_0j9
  · exact n3442_0_0j10
private theorem n3443_0_0j0 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t0
private theorem n3443_0_0j1 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t1
private theorem n3443_0_0j2 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t2
private theorem n3443_0_0j3 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t3
private theorem n3443_0_0j5 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t5
private theorem n3443_0_0j6 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3443_0_0v (fun _ => activeSpan125) n3443_0_0t6
private theorem n3443_0_0j7 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t7
private theorem n3443_0_0j8 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t8
private theorem n3443_0_0j9 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3443_0_0v (by simp) n3443_0_0t9
private theorem n3443_0_0j4 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3443_valid endpointValue3444_valid endpointPass3443_4
private theorem n3443_0_0j10 : SpanFeatureComponent (atomOwner ⟨3443,by decide⟩) 125 (⟨6951401,11059200,by decide,by decide⟩ : ℚ) (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3443_valid endpointValue3444_valid endpointPass3443_10
theorem atomReplay3443 : Numerics.SpanFeatureBounds (atomOwner ⟨3443,by decide⟩) (atomSpan ⟨3443,by decide⟩) (atomLeft ⟨3443,by decide⟩) (atomRight ⟨3443,by decide⟩) := by
  have hs : atomSpan ⟨3443,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3443,by decide⟩ = (⟨6951401,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3443,by decide⟩ = (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3443_0_0j0
  · exact n3443_0_0j1
  · exact n3443_0_0j2
  · exact n3443_0_0j3
  · exact n3443_0_0j4
  · exact n3443_0_0j5
  · exact n3443_0_0j6
  · exact n3443_0_0j7
  · exact n3443_0_0j8
  · exact n3443_0_0j9
  · exact n3443_0_0j10
private theorem n3444_0_0j0 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t0
private theorem n3444_0_0j1 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t1
private theorem n3444_0_0j2 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t2
private theorem n3444_0_0j3 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t3
private theorem n3444_0_0j5 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t5
private theorem n3444_0_0j6 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3444_0_0v (fun _ => activeSpan125) n3444_0_0t6
private theorem n3444_0_0j7 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t7
private theorem n3444_0_0j8 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t8
private theorem n3444_0_0j9 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3444_0_0v (by simp) n3444_0_0t9
private theorem n3444_0_0j4 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3444_valid endpointValue3445_valid endpointPass3444_4
private theorem n3444_0_0j10 : SpanFeatureComponent (atomOwner ⟨3444,by decide⟩) 125 (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) (⟨131822901,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3444_valid endpointValue3445_valid endpointPass3444_10
theorem atomReplay3444 : Numerics.SpanFeatureBounds (atomOwner ⟨3444,by decide⟩) (atomSpan ⟨3444,by decide⟩) (atomLeft ⟨3444,by decide⟩) (atomRight ⟨3444,by decide⟩) := by
  have hs : atomSpan ⟨3444,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3444,by decide⟩ = (⟨5694668579,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3444,by decide⟩ = (⟨131822901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3444_0_0j0
  · exact n3444_0_0j1
  · exact n3444_0_0j2
  · exact n3444_0_0j3
  · exact n3444_0_0j4
  · exact n3444_0_0j5
  · exact n3444_0_0j6
  · exact n3444_0_0j7
  · exact n3444_0_0j8
  · exact n3444_0_0j9
  · exact n3444_0_0j10
private theorem n3445_0_0j0 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t0
private theorem n3445_0_0j1 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t1
private theorem n3445_0_0j2 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t2
private theorem n3445_0_0j3 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t3
private theorem n3445_0_0j5 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t5
private theorem n3445_0_0j6 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3445_0_0v (fun _ => activeSpan125) n3445_0_0t6
private theorem n3445_0_0j7 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t7
private theorem n3445_0_0j8 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t8
private theorem n3445_0_0j9 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3445_0_0v (by simp) n3445_0_0t9
private theorem n3445_0_0j4 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3445_valid endpointValue3446_valid endpointPass3445_4
private theorem n3445_0_0j10 : SpanFeatureComponent (atomOwner ⟨3445,by decide⟩) 125 (⟨131822901,209715200,by decide,by decide⟩ : ℚ) (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3445_valid endpointValue3446_valid endpointPass3445_10
theorem atomReplay3445 : Numerics.SpanFeatureBounds (atomOwner ⟨3445,by decide⟩) (atomSpan ⟨3445,by decide⟩) (atomLeft ⟨3445,by decide⟩) (atomRight ⟨3445,by decide⟩) := by
  have hs : atomSpan ⟨3445,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3445,by decide⟩ = (⟨131822901,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3445,by decide⟩ = (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3445_0_0j0
  · exact n3445_0_0j1
  · exact n3445_0_0j2
  · exact n3445_0_0j3
  · exact n3445_0_0j4
  · exact n3445_0_0j5
  · exact n3445_0_0j6
  · exact n3445_0_0j7
  · exact n3445_0_0j8
  · exact n3445_0_0j9
  · exact n3445_0_0j10
private theorem n3446_0_0j0 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t0
private theorem n3446_0_0j1 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t1
private theorem n3446_0_0j2 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t2
private theorem n3446_0_0j3 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t3
private theorem n3446_0_0j5 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t5
private theorem n3446_0_0j6 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3446_0_0v (fun _ => activeSpan125) n3446_0_0t6
private theorem n3446_0_0j7 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t7
private theorem n3446_0_0j8 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t8
private theorem n3446_0_0j9 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3446_0_0v (by simp) n3446_0_0t9
private theorem n3446_0_0j4 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3446_valid endpointValue3447_valid endpointPass3446_4
private theorem n3446_0_0j10 : SpanFeatureComponent (atomOwner ⟨3446,by decide⟩) 125 (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) (⟨17796595,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3446_valid endpointValue3447_valid endpointPass3446_10
theorem atomReplay3446 : Numerics.SpanFeatureBounds (atomOwner ⟨3446,by decide⟩) (atomSpan ⟨3446,by decide⟩) (atomLeft ⟨3446,by decide⟩) (atomRight ⟨3446,by decide⟩) := by
  have hs : atomSpan ⟨3446,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3446,by decide⟩ = (⟨28474149653,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3446,by decide⟩ = (⟨17796595,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3446_0_0j0
  · exact n3446_0_0j1
  · exact n3446_0_0j2
  · exact n3446_0_0j3
  · exact n3446_0_0j4
  · exact n3446_0_0j5
  · exact n3446_0_0j6
  · exact n3446_0_0j7
  · exact n3446_0_0j8
  · exact n3446_0_0j9
  · exact n3446_0_0j10
private theorem n3447_0_0j0 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t0
private theorem n3447_0_0j1 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t1
private theorem n3447_0_0j2 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t2
private theorem n3447_0_0j3 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t3
private theorem n3447_0_0j5 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t5
private theorem n3447_0_0j6 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3447_0_0v (fun _ => activeSpan125) n3447_0_0t6
private theorem n3447_0_0j7 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t7
private theorem n3447_0_0j8 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t8
private theorem n3447_0_0j9 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3447_0_0v (by simp) n3447_0_0t9
private theorem n3447_0_0j4 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3447_valid endpointValue3448_valid endpointPass3447_4
private theorem n3447_0_0j10 : SpanFeatureComponent (atomOwner ⟨3447,by decide⟩) 125 (⟨17796595,28311552,by decide,by decide⟩ : ℚ) (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3447_valid endpointValue3448_valid endpointPass3447_10
theorem atomReplay3447 : Numerics.SpanFeatureBounds (atomOwner ⟨3447,by decide⟩) (atomSpan ⟨3447,by decide⟩) (atomLeft ⟨3447,by decide⟩) (atomRight ⟨3447,by decide⟩) := by
  have hs : atomSpan ⟨3447,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3447,by decide⟩ = (⟨17796595,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3447,by decide⟩ = (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3447_0_0j0
  · exact n3447_0_0j1
  · exact n3447_0_0j2
  · exact n3447_0_0j3
  · exact n3447_0_0j4
  · exact n3447_0_0j5
  · exact n3447_0_0j6
  · exact n3447_0_0j7
  · exact n3447_0_0j8
  · exact n3447_0_0j9
  · exact n3447_0_0j10
private theorem n3448_0_0j0 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t0
private theorem n3448_0_0j1 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t1
private theorem n3448_0_0j2 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t2
private theorem n3448_0_0j3 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t3
private theorem n3448_0_0j5 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t5
private theorem n3448_0_0j6 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3448_0_0v (fun _ => activeSpan125) n3448_0_0t6
private theorem n3448_0_0j7 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t7
private theorem n3448_0_0j8 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t8
private theorem n3448_0_0j9 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3448_0_0v (by simp) n3448_0_0t9
private theorem n3448_0_0j4 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3448_valid endpointValue3449_valid endpointPass3448_4
private theorem n3448_0_0j10 : SpanFeatureComponent (atomOwner ⟨3448,by decide⟩) 125 (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) (⟨142376773,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3448_valid endpointValue3449_valid endpointPass3448_10
theorem atomReplay3448 : Numerics.SpanFeatureBounds (atomOwner ⟨3448,by decide⟩) (atomSpan ⟨3448,by decide⟩) (atomLeft ⟨3448,by decide⟩) (atomRight ⟨3448,by decide⟩) := by
  have hs : atomSpan ⟨3448,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3448,by decide⟩ = (⟨1054627913,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3448,by decide⟩ = (⟨142376773,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3448_0_0j0
  · exact n3448_0_0j1
  · exact n3448_0_0j2
  · exact n3448_0_0j3
  · exact n3448_0_0j4
  · exact n3448_0_0j5
  · exact n3448_0_0j6
  · exact n3448_0_0j7
  · exact n3448_0_0j8
  · exact n3448_0_0j9
  · exact n3448_0_0j10
private theorem n3449_0_0j0 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t0
private theorem n3449_0_0j1 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t1
private theorem n3449_0_0j2 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t2
private theorem n3449_0_0j3 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t3
private theorem n3449_0_0j5 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t5
private theorem n3449_0_0j6 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3449_0_0v (fun _ => activeSpan125) n3449_0_0t6
private theorem n3449_0_0j7 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t7
private theorem n3449_0_0j8 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t8
private theorem n3449_0_0j9 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3449_0_0v (by simp) n3449_0_0t9
private theorem n3449_0_0j4 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3449_valid endpointValue3450_valid endpointPass3449_4
private theorem n3449_0_0j10 : SpanFeatureComponent (atomOwner ⟨3449,by decide⟩) 125 (⟨142376773,226492416,by decide,by decide⟩ : ℚ) (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3449_valid endpointValue3450_valid endpointPass3449_10
theorem atomReplay3449 : Numerics.SpanFeatureBounds (atomOwner ⟨3449,by decide⟩) (atomSpan ⟨3449,by decide⟩) (atomLeft ⟨3449,by decide⟩) (atomRight ⟨3449,by decide⟩) := by
  have hs : atomSpan ⟨3449,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3449,by decide⟩ = (⟨142376773,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3449,by decide⟩ = (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3449_0_0j0
  · exact n3449_0_0j1
  · exact n3449_0_0j2
  · exact n3449_0_0j3
  · exact n3449_0_0j4
  · exact n3449_0_0j5
  · exact n3449_0_0j6
  · exact n3449_0_0j7
  · exact n3449_0_0j8
  · exact n3449_0_0j9
  · exact n3449_0_0j10
private theorem n3450_0_0j0 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t0
private theorem n3450_0_0j1 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t1
private theorem n3450_0_0j2 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t2
private theorem n3450_0_0j3 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t3
private theorem n3450_0_0j5 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t5
private theorem n3450_0_0j6 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3450_0_0v (fun _ => activeSpan125) n3450_0_0t6
private theorem n3450_0_0j7 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t7
private theorem n3450_0_0j8 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t8
private theorem n3450_0_0j9 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3450_0_0v (by simp) n3450_0_0t9
private theorem n3450_0_0j4 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3450_valid endpointValue3451_valid endpointPass3450_4
private theorem n3450_0_0j10 : SpanFeatureComponent (atomOwner ⟨3450,by decide⟩) 125 (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) (⟨2059907,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3450_valid endpointValue3451_valid endpointPass3450_10
theorem atomReplay3450 : Numerics.SpanFeatureBounds (atomOwner ⟨3450,by decide⟩) (atomSpan ⟨3450,by decide⟩) (atomLeft ⟨3450,by decide⟩) (atomRight ⟨3450,by decide⟩) := by
  have hs : atomSpan ⟨3450,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3450,by decide⟩ = (⟨28475754841,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3450,by decide⟩ = (⟨2059907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3450_0_0j0
  · exact n3450_0_0j1
  · exact n3450_0_0j2
  · exact n3450_0_0j3
  · exact n3450_0_0j4
  · exact n3450_0_0j5
  · exact n3450_0_0j6
  · exact n3450_0_0j7
  · exact n3450_0_0j8
  · exact n3450_0_0j9
  · exact n3450_0_0j10
private theorem n3451_0_0j0 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t0
private theorem n3451_0_0j1 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t1
private theorem n3451_0_0j2 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t2
private theorem n3451_0_0j3 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t3
private theorem n3451_0_0j5 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t5
private theorem n3451_0_0j6 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3451_0_0v (fun _ => activeSpan125) n3451_0_0t6
private theorem n3451_0_0j7 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t7
private theorem n3451_0_0j8 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t8
private theorem n3451_0_0j9 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3451_0_0v (by simp) n3451_0_0t9
private theorem n3451_0_0j4 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3451_valid endpointValue3452_valid endpointPass3451_4
private theorem n3451_0_0j10 : SpanFeatureComponent (atomOwner ⟨3451,by decide⟩) 125 (⟨2059907,3276800,by decide,by decide⟩ : ℚ) (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3451_valid endpointValue3452_valid endpointPass3451_10
theorem atomReplay3451 : Numerics.SpanFeatureBounds (atomOwner ⟨3451,by decide⟩) (atomSpan ⟨3451,by decide⟩) (atomLeft ⟨3451,by decide⟩) (atomRight ⟨3451,by decide⟩) := by
  have hs : atomSpan ⟨3451,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3451,by decide⟩ = (⟨2059907,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3451,by decide⟩ = (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3451_0_0j0
  · exact n3451_0_0j1
  · exact n3451_0_0j2
  · exact n3451_0_0j3
  · exact n3451_0_0j4
  · exact n3451_0_0j5
  · exact n3451_0_0j6
  · exact n3451_0_0j7
  · exact n3451_0_0j8
  · exact n3451_0_0j9
  · exact n3451_0_0j10
private theorem n3452_0_0j0 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t0
private theorem n3452_0_0j1 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t1
private theorem n3452_0_0j2 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t2
private theorem n3452_0_0j3 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t3
private theorem n3452_0_0j5 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t5
private theorem n3452_0_0j6 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3452_0_0v (fun _ => activeSpan125) n3452_0_0t6
private theorem n3452_0_0j7 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t7
private theorem n3452_0_0j8 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t8
private theorem n3452_0_0j9 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3452_0_0v (by simp) n3452_0_0t9
private theorem n3452_0_0j4 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3452_valid endpointValue3453_valid endpointPass3452_4
private theorem n3452_0_0j10 : SpanFeatureComponent (atomOwner ⟨3452,by decide⟩) 125 (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3452_valid endpointValue3453_valid endpointPass3452_10
theorem atomReplay3452 : Numerics.SpanFeatureBounds (atomOwner ⟨3452,by decide⟩) (atomSpan ⟨3452,by decide⟩) (atomLeft ⟨3452,by decide⟩) (atomRight ⟨3452,by decide⟩) := by
  have hs : atomSpan ⟨3452,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3452,by decide⟩ = (⟨1139062127,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3452,by decide⟩ = (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3452_0_0j0
  · exact n3452_0_0j1
  · exact n3452_0_0j2
  · exact n3452_0_0j3
  · exact n3452_0_0j4
  · exact n3452_0_0j5
  · exact n3452_0_0j6
  · exact n3452_0_0j7
  · exact n3452_0_0j8
  · exact n3452_0_0j9
  · exact n3452_0_0j10
private theorem n3453_0_0j0 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t0
private theorem n3453_0_0j1 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t1
private theorem n3453_0_0j2 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t2
private theorem n3453_0_0j3 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t3
private theorem n3453_0_0j5 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t5
private theorem n3453_0_0j6 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3453_0_0v (fun _ => activeSpan125) n3453_0_0t6
private theorem n3453_0_0j7 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t7
private theorem n3453_0_0j8 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t8
private theorem n3453_0_0j9 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3453_0_0v (by simp) n3453_0_0t9
private theorem n3453_0_0j4 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3453_valid endpointValue3454_valid endpointPass3453_4
private theorem n3453_0_0j10 : SpanFeatureComponent (atomOwner ⟨3453,by decide⟩) 125 (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) (⟨210943323,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3453_valid endpointValue3454_valid endpointPass3453_10
theorem atomReplay3453 : Numerics.SpanFeatureBounds (atomOwner ⟨3453,by decide⟩) (atomSpan ⟨3453,by decide⟩) (atomLeft ⟨3453,by decide⟩) (atomRight ⟨3453,by decide⟩) := by
  have hs : atomSpan ⟨3453,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3453,by decide⟩ = (⟨3559618907,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3453,by decide⟩ = (⟨210943323,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3453_0_0j0
  · exact n3453_0_0j1
  · exact n3453_0_0j2
  · exact n3453_0_0j3
  · exact n3453_0_0j4
  · exact n3453_0_0j5
  · exact n3453_0_0j6
  · exact n3453_0_0j7
  · exact n3453_0_0j8
  · exact n3453_0_0j9
  · exact n3453_0_0j10
private theorem n3454_0_0j0 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t0
private theorem n3454_0_0j1 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t1
private theorem n3454_0_0j2 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t2
private theorem n3454_0_0j3 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t3
private theorem n3454_0_0j5 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t5
private theorem n3454_0_0j6 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3454_0_0v (fun _ => activeSpan125) n3454_0_0t6
private theorem n3454_0_0j7 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t7
private theorem n3454_0_0j8 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t8
private theorem n3454_0_0j9 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3454_0_0v (by simp) n3454_0_0t9
private theorem n3454_0_0j4 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3454_valid endpointValue3455_valid endpointPass3454_4
private theorem n3454_0_0j10 : SpanFeatureComponent (atomOwner ⟨3454,by decide⟩) 125 (⟨210943323,335544320,by decide,by decide⟩ : ℚ) (⟨444964769,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3454_valid endpointValue3455_valid endpointPass3454_10
theorem atomReplay3454 : Numerics.SpanFeatureBounds (atomOwner ⟨3454,by decide⟩) (atomSpan ⟨3454,by decide⟩) (atomLeft ⟨3454,by decide⟩) (atomRight ⟨3454,by decide⟩) := by
  have hs : atomSpan ⟨3454,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3454,by decide⟩ = (⟨210943323,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3454,by decide⟩ = (⟨444964769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3454_0_0j0
  · exact n3454_0_0j1
  · exact n3454_0_0j2
  · exact n3454_0_0j3
  · exact n3454_0_0j4
  · exact n3454_0_0j5
  · exact n3454_0_0j6
  · exact n3454_0_0j7
  · exact n3454_0_0j8
  · exact n3454_0_0j9
  · exact n3454_0_0j10
private theorem n3455_0_0j0 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t0
private theorem n3455_0_0j1 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t1
private theorem n3455_0_0j2 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t2
private theorem n3455_0_0j3 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t3
private theorem n3455_0_0j5 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t5
private theorem n3455_0_0j6 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes125) n3455_0_0v (fun _ => activeSpan125) n3455_0_0t6
private theorem n3455_0_0j7 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t7
private theorem n3455_0_0j8 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t8
private theorem n3455_0_0j9 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n3455_0_0v (by simp) n3455_0_0t9
private theorem n3455_0_0j4 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion132.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue3455_valid endpointValue3456_valid endpointPass3455_4
private theorem n3455_0_0j10 : SpanFeatureComponent (atomOwner ⟨3455,by decide⟩) 125 (⟨444964769,707788800,by decide,by decide⟩ : ℚ) (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion380.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue3455_valid endpointValue3456_valid endpointPass3455_10
theorem atomReplay3455 : Numerics.SpanFeatureBounds (atomOwner ⟨3455,by decide⟩) (atomSpan ⟨3455,by decide⟩) (atomLeft ⟨3455,by decide⟩) (atomRight ⟨3455,by decide⟩) := by
  have hs : atomSpan ⟨3455,by decide⟩ = 125 := by decide +kernel
  have hl : atomLeft ⟨3455,by decide⟩ = (⟨444964769,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨3455,by decide⟩ = (⟨28478141083,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n3455_0_0j0
  · exact n3455_0_0j1
  · exact n3455_0_0j2
  · exact n3455_0_0j3
  · exact n3455_0_0j4
  · exact n3455_0_0j5
  · exact n3455_0_0j6
  · exact n3455_0_0j7
  · exact n3455_0_0j8
  · exact n3455_0_0j9
  · exact n3455_0_0j10

theorem replayPart107 : CoversIndices AtomReplayed 3424 3456 := by
  refine coversIndices_of_fin (P := AtomReplayed) 3424 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay3424
  · intro h
    exact atomReplay3425
  · intro h
    exact atomReplay3426
  · intro h
    exact atomReplay3427
  · intro h
    exact atomReplay3428
  · intro h
    exact atomReplay3429
  · intro h
    exact atomReplay3430
  · intro h
    exact atomReplay3431
  · intro h
    exact atomReplay3432
  · intro h
    exact atomReplay3433
  · intro h
    exact atomReplay3434
  · intro h
    exact atomReplay3435
  · intro h
    exact atomReplay3436
  · intro h
    exact atomReplay3437
  · intro h
    exact atomReplay3438
  · intro h
    exact atomReplay3439
  · intro h
    exact atomReplay3440
  · intro h
    exact atomReplay3441
  · intro h
    exact atomReplay3442
  · intro h
    exact atomReplay3443
  · intro h
    exact atomReplay3444
  · intro h
    exact atomReplay3445
  · intro h
    exact atomReplay3446
  · intro h
    exact atomReplay3447
  · intro h
    exact atomReplay3448
  · intro h
    exact atomReplay3449
  · intro h
    exact atomReplay3450
  · intro h
    exact atomReplay3451
  · intro h
    exact atomReplay3452
  · intro h
    exact atomReplay3453
  · intro h
    exact atomReplay3454
  · intro h
    exact atomReplay3455
end Frankl.CertificateFeature
