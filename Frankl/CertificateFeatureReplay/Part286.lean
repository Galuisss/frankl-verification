import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part286
import Frankl.CertificateFeatureReplay.Part284
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n9152_0_0j0 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t0
private theorem n9152_0_0j1 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t1
private theorem n9152_0_0j2 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t2
private theorem n9152_0_0j3 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t3
private theorem n9152_0_0j5 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t5
private theorem n9152_0_0j6 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9152_0_0v (fun _ => activeSpan134) n9152_0_0t6
private theorem n9152_0_0j7 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t7
private theorem n9152_0_0j8 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t8
private theorem n9152_0_0j9 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9152_0_0v (by simp) n9152_0_0t9
private theorem n9152_0_0j4 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9152_valid endpointValue9153_valid endpointPass9152_4
private theorem n9152_0_0j10 : SpanFeatureComponent (atomOwner ⟨9152,by decide⟩) 134 (⟨1492657,2211840,by decide,by decide⟩ : ℚ) (⟨477660331,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9152_valid endpointValue9153_valid endpointPass9152_10
theorem atomReplay9152 : Numerics.SpanFeatureBounds (atomOwner ⟨9152,by decide⟩) (atomSpan ⟨9152,by decide⟩) (atomLeft ⟨9152,by decide⟩) (atomRight ⟨9152,by decide⟩) := by
  have hs : atomSpan ⟨9152,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9152,by decide⟩ = (⟨1492657,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9152,by decide⟩ = (⟨477660331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9152_0_0j0
  · exact n9152_0_0j1
  · exact n9152_0_0j2
  · exact n9152_0_0j3
  · exact n9152_0_0j4
  · exact n9152_0_0j5
  · exact n9152_0_0j6
  · exact n9152_0_0j7
  · exact n9152_0_0j8
  · exact n9152_0_0j9
  · exact n9152_0_0j10
private theorem n9153_0_0j0 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t0
private theorem n9153_0_0j1 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t1
private theorem n9153_0_0j2 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t2
private theorem n9153_0_0j3 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t3
private theorem n9153_0_0j5 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t5
private theorem n9153_0_0j6 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9153_0_0v (fun _ => activeSpan134) n9153_0_0t6
private theorem n9153_0_0j7 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t7
private theorem n9153_0_0j8 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t8
private theorem n9153_0_0j9 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9153_0_0v (by simp) n9153_0_0t9
private theorem n9153_0_0j4 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9153_valid endpointValue9154_valid endpointPass9153_4
private theorem n9153_0_0j10 : SpanFeatureComponent (atomOwner ⟨9153,by decide⟩) 134 (⟨477660331,707788800,by decide,by decide⟩ : ℚ) (⟨442287,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9153_valid endpointValue9154_valid endpointPass9153_10
theorem atomReplay9153 : Numerics.SpanFeatureBounds (atomOwner ⟨9153,by decide⟩) (atomSpan ⟨9153,by decide⟩) (atomLeft ⟨9153,by decide⟩) (atomRight ⟨9153,by decide⟩) := by
  have hs : atomSpan ⟨9153,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9153,by decide⟩ = (⟨477660331,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9153,by decide⟩ = (⟨442287,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9153_0_0j0
  · exact n9153_0_0j1
  · exact n9153_0_0j2
  · exact n9153_0_0j3
  · exact n9153_0_0j4
  · exact n9153_0_0j5
  · exact n9153_0_0j6
  · exact n9153_0_0j7
  · exact n9153_0_0j8
  · exact n9153_0_0j9
  · exact n9153_0_0j10
private theorem n9154_0_0j0 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t0
private theorem n9154_0_0j1 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t1
private theorem n9154_0_0j2 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t2
private theorem n9154_0_0j3 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t3
private theorem n9154_0_0j5 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t5
private theorem n9154_0_0j6 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9154_0_0v (fun _ => activeSpan134) n9154_0_0t6
private theorem n9154_0_0j7 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t7
private theorem n9154_0_0j8 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t8
private theorem n9154_0_0j9 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9154_0_0v (by simp) n9154_0_0t9
private theorem n9154_0_0j4 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9154_valid endpointValue9155_valid endpointPass9154_4
private theorem n9154_0_0j10 : SpanFeatureComponent (atomOwner ⟨9154,by decide⟩) 134 (⟨442287,655360,by decide,by decide⟩ : ℚ) (⟨477679121,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9154_valid endpointValue9155_valid endpointPass9154_10
theorem atomReplay9154 : Numerics.SpanFeatureBounds (atomOwner ⟨9154,by decide⟩) (atomSpan ⟨9154,by decide⟩) (atomLeft ⟨9154,by decide⟩) (atomRight ⟨9154,by decide⟩) := by
  have hs : atomSpan ⟨9154,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9154,by decide⟩ = (⟨442287,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9154,by decide⟩ = (⟨477679121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9154_0_0j0
  · exact n9154_0_0j1
  · exact n9154_0_0j2
  · exact n9154_0_0j3
  · exact n9154_0_0j4
  · exact n9154_0_0j5
  · exact n9154_0_0j6
  · exact n9154_0_0j7
  · exact n9154_0_0j8
  · exact n9154_0_0j9
  · exact n9154_0_0j10
private theorem n9155_0_0j0 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t0
private theorem n9155_0_0j1 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t1
private theorem n9155_0_0j2 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t2
private theorem n9155_0_0j3 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t3
private theorem n9155_0_0j5 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t5
private theorem n9155_0_0j6 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9155_0_0v (fun _ => activeSpan134) n9155_0_0t6
private theorem n9155_0_0j7 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t7
private theorem n9155_0_0j8 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t8
private theorem n9155_0_0j9 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9155_0_0v (by simp) n9155_0_0t9
private theorem n9155_0_0j4 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9155_valid endpointValue9156_valid endpointPass9155_4
private theorem n9155_0_0j10 : SpanFeatureComponent (atomOwner ⟨9155,by decide⟩) 134 (⟨477679121,707788800,by decide,by decide⟩ : ℚ) (⟨116623,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9155_valid endpointValue9156_valid endpointPass9155_10
theorem atomReplay9155 : Numerics.SpanFeatureBounds (atomOwner ⟨9155,by decide⟩) (atomSpan ⟨9155,by decide⟩) (atomLeft ⟨9155,by decide⟩) (atomRight ⟨9155,by decide⟩) := by
  have hs : atomSpan ⟨9155,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9155,by decide⟩ = (⟨477679121,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9155,by decide⟩ = (⟨116623,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9155_0_0j0
  · exact n9155_0_0j1
  · exact n9155_0_0j2
  · exact n9155_0_0j3
  · exact n9155_0_0j4
  · exact n9155_0_0j5
  · exact n9155_0_0j6
  · exact n9155_0_0j7
  · exact n9155_0_0j8
  · exact n9155_0_0j9
  · exact n9155_0_0j10
private theorem n9156_0_0j0 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t0
private theorem n9156_0_0j1 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t1
private theorem n9156_0_0j2 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t2
private theorem n9156_0_0j3 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t3
private theorem n9156_0_0j5 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t5
private theorem n9156_0_0j6 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9156_0_0v (fun _ => activeSpan134) n9156_0_0t6
private theorem n9156_0_0j7 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t7
private theorem n9156_0_0j8 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t8
private theorem n9156_0_0j9 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9156_0_0v (by simp) n9156_0_0t9
private theorem n9156_0_0j4 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9156_valid endpointValue9157_valid endpointPass9156_4
private theorem n9156_0_0j10 : SpanFeatureComponent (atomOwner ⟨9156,by decide⟩) 134 (⟨116623,172800,by decide,by decide⟩ : ℚ) (⟨3538489,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9156_valid endpointValue9157_valid endpointPass9156_10
theorem atomReplay9156 : Numerics.SpanFeatureBounds (atomOwner ⟨9156,by decide⟩) (atomSpan ⟨9156,by decide⟩) (atomLeft ⟨9156,by decide⟩) (atomRight ⟨9156,by decide⟩) := by
  have hs : atomSpan ⟨9156,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9156,by decide⟩ = (⟨116623,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9156,by decide⟩ = (⟨3538489,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9156_0_0j0
  · exact n9156_0_0j1
  · exact n9156_0_0j2
  · exact n9156_0_0j3
  · exact n9156_0_0j4
  · exact n9156_0_0j5
  · exact n9156_0_0j6
  · exact n9156_0_0j7
  · exact n9156_0_0j8
  · exact n9156_0_0j9
  · exact n9156_0_0j10
private theorem n9157_0_0j0 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t0
private theorem n9157_0_0j1 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t1
private theorem n9157_0_0j2 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t2
private theorem n9157_0_0j3 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t3
private theorem n9157_0_0j5 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t5
private theorem n9157_0_0j6 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9157_0_0v (fun _ => activeSpan134) n9157_0_0t6
private theorem n9157_0_0j7 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t7
private theorem n9157_0_0j8 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t8
private theorem n9157_0_0j9 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9157_0_0v (by simp) n9157_0_0t9
private theorem n9157_0_0j4 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9157_valid endpointValue9158_valid endpointPass9157_4
private theorem n9157_0_0j10 : SpanFeatureComponent (atomOwner ⟨9157,by decide⟩) 134 (⟨3538489,5242880,by decide,by decide⟩ : ℚ) (⟨59712967,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9157_valid endpointValue9158_valid endpointPass9157_10
theorem atomReplay9157 : Numerics.SpanFeatureBounds (atomOwner ⟨9157,by decide⟩) (atomSpan ⟨9157,by decide⟩) (atomLeft ⟨9157,by decide⟩) (atomRight ⟨9157,by decide⟩) := by
  have hs : atomSpan ⟨9157,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9157,by decide⟩ = (⟨3538489,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9157,by decide⟩ = (⟨59712967,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9157_0_0j0
  · exact n9157_0_0j1
  · exact n9157_0_0j2
  · exact n9157_0_0j3
  · exact n9157_0_0j4
  · exact n9157_0_0j5
  · exact n9157_0_0j6
  · exact n9157_0_0j7
  · exact n9157_0_0j8
  · exact n9157_0_0j9
  · exact n9157_0_0j10
private theorem n9158_0_0j0 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t0
private theorem n9158_0_0j1 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t1
private theorem n9158_0_0j2 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t2
private theorem n9158_0_0j3 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t3
private theorem n9158_0_0j5 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t5
private theorem n9158_0_0j6 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9158_0_0v (fun _ => activeSpan134) n9158_0_0t6
private theorem n9158_0_0j7 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t7
private theorem n9158_0_0j8 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t8
private theorem n9158_0_0j9 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9158_0_0v (by simp) n9158_0_0t9
private theorem n9158_0_0j4 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9158_valid endpointValue9159_valid endpointPass9158_4
private theorem n9158_0_0j10 : SpanFeatureComponent (atomOwner ⟨9158,by decide⟩) 134 (⟨59712967,88473600,by decide,by decide⟩ : ℚ) (⟨95542193,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9158_valid endpointValue9159_valid endpointPass9158_10
theorem atomReplay9158 : Numerics.SpanFeatureBounds (atomOwner ⟨9158,by decide⟩) (atomSpan ⟨9158,by decide⟩) (atomLeft ⟨9158,by decide⟩) (atomRight ⟨9158,by decide⟩) := by
  have hs : atomSpan ⟨9158,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9158,by decide⟩ = (⟨59712967,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9158,by decide⟩ = (⟨95542193,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9158_0_0j0
  · exact n9158_0_0j1
  · exact n9158_0_0j2
  · exact n9158_0_0j3
  · exact n9158_0_0j4
  · exact n9158_0_0j5
  · exact n9158_0_0j6
  · exact n9158_0_0j7
  · exact n9158_0_0j8
  · exact n9158_0_0j9
  · exact n9158_0_0j10
private theorem n9159_0_0j0 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t0
private theorem n9159_0_0j1 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t1
private theorem n9159_0_0j2 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t2
private theorem n9159_0_0j3 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t3
private theorem n9159_0_0j5 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t5
private theorem n9159_0_0j6 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9159_0_0v (fun _ => activeSpan134) n9159_0_0t6
private theorem n9159_0_0j7 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t7
private theorem n9159_0_0j8 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t8
private theorem n9159_0_0j9 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9159_0_0v (by simp) n9159_0_0t9
private theorem n9159_0_0j4 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9159_valid endpointValue9160_valid endpointPass9159_4
private theorem n9159_0_0j10 : SpanFeatureComponent (atomOwner ⟨9159,by decide⟩) 134 (⟨95542193,141557760,by decide,by decide⟩ : ℚ) (⟨276457,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9159_valid endpointValue9160_valid endpointPass9159_10
theorem atomReplay9159 : Numerics.SpanFeatureBounds (atomOwner ⟨9159,by decide⟩) (atomSpan ⟨9159,by decide⟩) (atomLeft ⟨9159,by decide⟩) (atomRight ⟨9159,by decide⟩) := by
  have hs : atomSpan ⟨9159,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9159,by decide⟩ = (⟨95542193,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9159,by decide⟩ = (⟨276457,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9159_0_0j0
  · exact n9159_0_0j1
  · exact n9159_0_0j2
  · exact n9159_0_0j3
  · exact n9159_0_0j4
  · exact n9159_0_0j5
  · exact n9159_0_0j6
  · exact n9159_0_0j7
  · exact n9159_0_0j8
  · exact n9159_0_0j9
  · exact n9159_0_0j10
private theorem n9160_0_0j0 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t0
private theorem n9160_0_0j1 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t1
private theorem n9160_0_0j2 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t2
private theorem n9160_0_0j3 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t3
private theorem n9160_0_0j5 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t5
private theorem n9160_0_0j6 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9160_0_0v (fun _ => activeSpan134) n9160_0_0t6
private theorem n9160_0_0j7 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t7
private theorem n9160_0_0j8 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t8
private theorem n9160_0_0j9 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9160_0_0v (by simp) n9160_0_0t9
private theorem n9160_0_0j4 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9160_valid endpointValue9161_valid endpointPass9160_4
private theorem n9160_0_0j10 : SpanFeatureComponent (atomOwner ⟨9160,by decide⟩) 134 (⟨276457,409600,by decide,by decide⟩ : ℚ) (⟨477723923,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9160_valid endpointValue9161_valid endpointPass9160_10
theorem atomReplay9160 : Numerics.SpanFeatureBounds (atomOwner ⟨9160,by decide⟩) (atomSpan ⟨9160,by decide⟩) (atomLeft ⟨9160,by decide⟩) (atomRight ⟨9160,by decide⟩) := by
  have hs : atomSpan ⟨9160,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9160,by decide⟩ = (⟨276457,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9160,by decide⟩ = (⟨477723923,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9160_0_0j0
  · exact n9160_0_0j1
  · exact n9160_0_0j2
  · exact n9160_0_0j3
  · exact n9160_0_0j4
  · exact n9160_0_0j5
  · exact n9160_0_0j6
  · exact n9160_0_0j7
  · exact n9160_0_0j8
  · exact n9160_0_0j9
  · exact n9160_0_0j10
private theorem n9161_0_0j0 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t0
private theorem n9161_0_0j1 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t1
private theorem n9161_0_0j2 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t2
private theorem n9161_0_0j3 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t3
private theorem n9161_0_0j5 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t5
private theorem n9161_0_0j6 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9161_0_0v (fun _ => activeSpan134) n9161_0_0t6
private theorem n9161_0_0j7 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t7
private theorem n9161_0_0j8 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t8
private theorem n9161_0_0j9 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9161_0_0v (by simp) n9161_0_0t9
private theorem n9161_0_0j4 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9161_valid endpointValue9162_valid endpointPass9161_4
private theorem n9161_0_0j10 : SpanFeatureComponent (atomOwner ⟨9161,by decide⟩) 134 (⟨477723923,707788800,by decide,by decide⟩ : ℚ) (⟨11943241,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9161_valid endpointValue9162_valid endpointPass9161_10
theorem atomReplay9161 : Numerics.SpanFeatureBounds (atomOwner ⟨9161,by decide⟩) (atomSpan ⟨9161,by decide⟩) (atomLeft ⟨9161,by decide⟩) (atomRight ⟨9161,by decide⟩) := by
  have hs : atomSpan ⟨9161,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9161,by decide⟩ = (⟨477723923,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9161,by decide⟩ = (⟨11943241,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9161_0_0j0
  · exact n9161_0_0j1
  · exact n9161_0_0j2
  · exact n9161_0_0j3
  · exact n9161_0_0j4
  · exact n9161_0_0j5
  · exact n9161_0_0j6
  · exact n9161_0_0j7
  · exact n9161_0_0j8
  · exact n9161_0_0j9
  · exact n9161_0_0j10
private theorem n9162_0_0j0 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t0
private theorem n9162_0_0j1 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t1
private theorem n9162_0_0j2 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t2
private theorem n9162_0_0j3 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t3
private theorem n9162_0_0j5 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t5
private theorem n9162_0_0j6 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9162_0_0v (fun _ => activeSpan134) n9162_0_0t6
private theorem n9162_0_0j7 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t7
private theorem n9162_0_0j8 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t8
private theorem n9162_0_0j9 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9162_0_0v (by simp) n9162_0_0t9
private theorem n9162_0_0j4 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9162_valid endpointValue9163_valid endpointPass9162_4
private theorem n9162_0_0j10 : SpanFeatureComponent (atomOwner ⟨9162,by decide⟩) 134 (⟨11943241,17694720,by decide,by decide⟩ : ℚ) (⟨186617,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9162_valid endpointValue9163_valid endpointPass9162_10
theorem atomReplay9162 : Numerics.SpanFeatureBounds (atomOwner ⟨9162,by decide⟩) (atomSpan ⟨9162,by decide⟩) (atomLeft ⟨9162,by decide⟩) (atomRight ⟨9162,by decide⟩) := by
  have hs : atomSpan ⟨9162,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9162,by decide⟩ = (⟨11943241,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9162,by decide⟩ = (⟨186617,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9162_0_0j0
  · exact n9162_0_0j1
  · exact n9162_0_0j2
  · exact n9162_0_0j3
  · exact n9162_0_0j4
  · exact n9162_0_0j5
  · exact n9162_0_0j6
  · exact n9162_0_0j7
  · exact n9162_0_0j8
  · exact n9162_0_0j9
  · exact n9162_0_0j10
private theorem n9163_0_0j0 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t0
private theorem n9163_0_0j1 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t1
private theorem n9163_0_0j2 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t2
private theorem n9163_0_0j3 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t3
private theorem n9163_0_0j5 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t5
private theorem n9163_0_0j6 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9163_0_0v (fun _ => activeSpan134) n9163_0_0t6
private theorem n9163_0_0j7 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t7
private theorem n9163_0_0j8 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t8
private theorem n9163_0_0j9 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9163_0_0v (by simp) n9163_0_0t9
private theorem n9163_0_0j4 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9163_valid endpointValue9164_valid endpointPass9163_4
private theorem n9163_0_0j10 : SpanFeatureComponent (atomOwner ⟨9163,by decide⟩) 134 (⟨186617,276480,by decide,by decide⟩ : ℚ) (⟨2211793,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9163_valid endpointValue9164_valid endpointPass9163_10
theorem atomReplay9163 : Numerics.SpanFeatureBounds (atomOwner ⟨9163,by decide⟩) (atomSpan ⟨9163,by decide⟩) (atomLeft ⟨9163,by decide⟩) (atomRight ⟨9163,by decide⟩) := by
  have hs : atomSpan ⟨9163,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9163,by decide⟩ = (⟨186617,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9163,by decide⟩ = (⟨2211793,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9163_0_0j0
  · exact n9163_0_0j1
  · exact n9163_0_0j2
  · exact n9163_0_0j3
  · exact n9163_0_0j4
  · exact n9163_0_0j5
  · exact n9163_0_0j6
  · exact n9163_0_0j7
  · exact n9163_0_0j8
  · exact n9163_0_0j9
  · exact n9163_0_0j10
private theorem n9164_0_0j0 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t0
private theorem n9164_0_0j1 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t1
private theorem n9164_0_0j2 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t2
private theorem n9164_0_0j3 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t3
private theorem n9164_0_0j5 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t5
private theorem n9164_0_0j6 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9164_0_0v (fun _ => activeSpan134) n9164_0_0t6
private theorem n9164_0_0j7 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t7
private theorem n9164_0_0j8 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t8
private theorem n9164_0_0j9 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9164_0_0v (by simp) n9164_0_0t9
private theorem n9164_0_0j4 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9164_valid endpointValue9165_valid endpointPass9164_4
private theorem n9164_0_0j10 : SpanFeatureComponent (atomOwner ⟨9164,by decide⟩) 134 (⟨2211793,3276800,by decide,by decide⟩ : ℚ) (⟨7464889,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9164_valid endpointValue9165_valid endpointPass9164_10
theorem atomReplay9164 : Numerics.SpanFeatureBounds (atomOwner ⟨9164,by decide⟩) (atomSpan ⟨9164,by decide⟩) (atomLeft ⟨9164,by decide⟩) (atomRight ⟨9164,by decide⟩) := by
  have hs : atomSpan ⟨9164,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9164,by decide⟩ = (⟨2211793,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9164,by decide⟩ = (⟨7464889,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9164_0_0j0
  · exact n9164_0_0j1
  · exact n9164_0_0j2
  · exact n9164_0_0j3
  · exact n9164_0_0j4
  · exact n9164_0_0j5
  · exact n9164_0_0j6
  · exact n9164_0_0j7
  · exact n9164_0_0j8
  · exact n9164_0_0j9
  · exact n9164_0_0j10
private theorem n9165_0_0j0 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t0
private theorem n9165_0_0j1 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t1
private theorem n9165_0_0j2 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t2
private theorem n9165_0_0j3 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t3
private theorem n9165_0_0j5 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t5
private theorem n9165_0_0j6 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n9165_0_0v (fun _ => activeSpan134) n9165_0_0t6
private theorem n9165_0_0j7 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t7
private theorem n9165_0_0j8 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t8
private theorem n9165_0_0j9 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9165_0_0v (by simp) n9165_0_0t9
private theorem n9165_0_0j4 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9165_valid endpointValue9166_valid endpointPass9165_4
private theorem n9165_0_0j10 : SpanFeatureComponent (atomOwner ⟨9165,by decide⟩) 134 (⟨7464889,11059200,by decide,by decide⟩ : ℚ) (⟨27,40,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9165_valid endpointValue9166_valid endpointPass9165_10
theorem atomReplay9165 : Numerics.SpanFeatureBounds (atomOwner ⟨9165,by decide⟩) (atomSpan ⟨9165,by decide⟩) (atomLeft ⟨9165,by decide⟩) (atomRight ⟨9165,by decide⟩) := by
  have hs : atomSpan ⟨9165,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨9165,by decide⟩ = (⟨7464889,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9165,by decide⟩ = (⟨27,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9165_0_0j0
  · exact n9165_0_0j1
  · exact n9165_0_0j2
  · exact n9165_0_0j3
  · exact n9165_0_0j4
  · exact n9165_0_0j5
  · exact n9165_0_0j6
  · exact n9165_0_0j7
  · exact n9165_0_0j8
  · exact n9165_0_0j9
  · exact n9165_0_0j10
private theorem n9166_0_0j0 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t0
private theorem n9166_0_0j1 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t1
private theorem n9166_0_0j2 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t2
private theorem n9166_0_0j3 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t3
private theorem n9166_0_0j5 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t5
private theorem n9166_0_0j6 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9166_0_0v (fun _ => activeSpan135) n9166_0_0t6
private theorem n9166_0_0j7 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t7
private theorem n9166_0_0j8 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t8
private theorem n9166_0_0j9 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9166_0_0v (by simp) n9166_0_0t9
private theorem n9166_0_0j4 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9166_valid endpointValue9167_valid endpointPass9166_4
private theorem n9166_0_0j10 : SpanFeatureComponent (atomOwner ⟨9166,by decide⟩) 135 (⟨27,40,by decide,by decide⟩ : ℚ) (⟨7465031,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9166_valid endpointValue9167_valid endpointPass9166_10
theorem atomReplay9166 : Numerics.SpanFeatureBounds (atomOwner ⟨9166,by decide⟩) (atomSpan ⟨9166,by decide⟩) (atomLeft ⟨9166,by decide⟩) (atomRight ⟨9166,by decide⟩) := by
  have hs : atomSpan ⟨9166,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9166,by decide⟩ = (⟨27,40,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9166,by decide⟩ = (⟨7465031,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9166_0_0j0
  · exact n9166_0_0j1
  · exact n9166_0_0j2
  · exact n9166_0_0j3
  · exact n9166_0_0j4
  · exact n9166_0_0j5
  · exact n9166_0_0j6
  · exact n9166_0_0j7
  · exact n9166_0_0j8
  · exact n9166_0_0j9
  · exact n9166_0_0j10
private theorem n9167_0_0j0 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t0
private theorem n9167_0_0j1 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t1
private theorem n9167_0_0j2 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t2
private theorem n9167_0_0j3 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t3
private theorem n9167_0_0j5 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t5
private theorem n9167_0_0j6 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9167_0_0v (fun _ => activeSpan135) n9167_0_0t6
private theorem n9167_0_0j7 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t7
private theorem n9167_0_0j8 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t8
private theorem n9167_0_0j9 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9167_0_0v (by simp) n9167_0_0t9
private theorem n9167_0_0j4 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9167_valid endpointValue9168_valid endpointPass9167_4
private theorem n9167_0_0j10 : SpanFeatureComponent (atomOwner ⟨9167,by decide⟩) 135 (⟨7465031,11059200,by decide,by decide⟩ : ℚ) (⟨2211887,3276800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9167_valid endpointValue9168_valid endpointPass9167_10
theorem atomReplay9167 : Numerics.SpanFeatureBounds (atomOwner ⟨9167,by decide⟩) (atomSpan ⟨9167,by decide⟩) (atomLeft ⟨9167,by decide⟩) (atomRight ⟨9167,by decide⟩) := by
  have hs : atomSpan ⟨9167,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9167,by decide⟩ = (⟨7465031,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9167,by decide⟩ = (⟨2211887,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9167_0_0j0
  · exact n9167_0_0j1
  · exact n9167_0_0j2
  · exact n9167_0_0j3
  · exact n9167_0_0j4
  · exact n9167_0_0j5
  · exact n9167_0_0j6
  · exact n9167_0_0j7
  · exact n9167_0_0j8
  · exact n9167_0_0j9
  · exact n9167_0_0j10
private theorem n9168_0_0j0 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t0
private theorem n9168_0_0j1 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t1
private theorem n9168_0_0j2 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t2
private theorem n9168_0_0j3 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t3
private theorem n9168_0_0j5 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t5
private theorem n9168_0_0j6 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9168_0_0v (fun _ => activeSpan135) n9168_0_0t6
private theorem n9168_0_0j7 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t7
private theorem n9168_0_0j8 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t8
private theorem n9168_0_0j9 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9168_0_0v (by simp) n9168_0_0t9
private theorem n9168_0_0j4 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9168_valid endpointValue9169_valid endpointPass9168_4
private theorem n9168_0_0j10 : SpanFeatureComponent (atomOwner ⟨9168,by decide⟩) 135 (⟨2211887,3276800,by decide,by decide⟩ : ℚ) (⟨186631,276480,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9168_valid endpointValue9169_valid endpointPass9168_10
theorem atomReplay9168 : Numerics.SpanFeatureBounds (atomOwner ⟨9168,by decide⟩) (atomSpan ⟨9168,by decide⟩) (atomLeft ⟨9168,by decide⟩) (atomRight ⟨9168,by decide⟩) := by
  have hs : atomSpan ⟨9168,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9168,by decide⟩ = (⟨2211887,3276800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9168,by decide⟩ = (⟨186631,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9168_0_0j0
  · exact n9168_0_0j1
  · exact n9168_0_0j2
  · exact n9168_0_0j3
  · exact n9168_0_0j4
  · exact n9168_0_0j5
  · exact n9168_0_0j6
  · exact n9168_0_0j7
  · exact n9168_0_0j8
  · exact n9168_0_0j9
  · exact n9168_0_0j10
private theorem n9169_0_0j0 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t0
private theorem n9169_0_0j1 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t1
private theorem n9169_0_0j2 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t2
private theorem n9169_0_0j3 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t3
private theorem n9169_0_0j5 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t5
private theorem n9169_0_0j6 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9169_0_0v (fun _ => activeSpan135) n9169_0_0t6
private theorem n9169_0_0j7 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t7
private theorem n9169_0_0j8 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t8
private theorem n9169_0_0j9 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9169_0_0v (by simp) n9169_0_0t9
private theorem n9169_0_0j4 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9169_valid endpointValue9170_valid endpointPass9169_4
private theorem n9169_0_0j10 : SpanFeatureComponent (atomOwner ⟨9169,by decide⟩) 135 (⟨186631,276480,by decide,by decide⟩ : ℚ) (⟨11944631,17694720,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9169_valid endpointValue9170_valid endpointPass9169_10
theorem atomReplay9169 : Numerics.SpanFeatureBounds (atomOwner ⟨9169,by decide⟩) (atomSpan ⟨9169,by decide⟩) (atomLeft ⟨9169,by decide⟩) (atomRight ⟨9169,by decide⟩) := by
  have hs : atomSpan ⟨9169,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9169,by decide⟩ = (⟨186631,276480,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9169,by decide⟩ = (⟨11944631,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9169_0_0j0
  · exact n9169_0_0j1
  · exact n9169_0_0j2
  · exact n9169_0_0j3
  · exact n9169_0_0j4
  · exact n9169_0_0j5
  · exact n9169_0_0j6
  · exact n9169_0_0j7
  · exact n9169_0_0j8
  · exact n9169_0_0j9
  · exact n9169_0_0j10
private theorem n9170_0_0j0 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t0
private theorem n9170_0_0j1 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t1
private theorem n9170_0_0j2 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t2
private theorem n9170_0_0j3 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t3
private theorem n9170_0_0j5 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t5
private theorem n9170_0_0j6 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9170_0_0v (fun _ => activeSpan135) n9170_0_0t6
private theorem n9170_0_0j7 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t7
private theorem n9170_0_0j8 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t8
private theorem n9170_0_0j9 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9170_0_0v (by simp) n9170_0_0t9
private theorem n9170_0_0j4 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9170_valid endpointValue9171_valid endpointPass9170_4
private theorem n9170_0_0j10 : SpanFeatureComponent (atomOwner ⟨9170,by decide⟩) 135 (⟨11944631,17694720,by decide,by decide⟩ : ℚ) (⟨276503,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9170_valid endpointValue9171_valid endpointPass9170_10
theorem atomReplay9170 : Numerics.SpanFeatureBounds (atomOwner ⟨9170,by decide⟩) (atomSpan ⟨9170,by decide⟩) (atomLeft ⟨9170,by decide⟩) (atomRight ⟨9170,by decide⟩) := by
  have hs : atomSpan ⟨9170,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9170,by decide⟩ = (⟨11944631,17694720,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9170,by decide⟩ = (⟨276503,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9170_0_0j0
  · exact n9170_0_0j1
  · exact n9170_0_0j2
  · exact n9170_0_0j3
  · exact n9170_0_0j4
  · exact n9170_0_0j5
  · exact n9170_0_0j6
  · exact n9170_0_0j7
  · exact n9170_0_0j8
  · exact n9170_0_0j9
  · exact n9170_0_0j10
private theorem n9171_0_0j0 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t0
private theorem n9171_0_0j1 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t1
private theorem n9171_0_0j2 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t2
private theorem n9171_0_0j3 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t3
private theorem n9171_0_0j5 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t5
private theorem n9171_0_0j6 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9171_0_0v (fun _ => activeSpan135) n9171_0_0t6
private theorem n9171_0_0j7 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t7
private theorem n9171_0_0j8 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t8
private theorem n9171_0_0j9 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9171_0_0v (by simp) n9171_0_0t9
private theorem n9171_0_0j4 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9171_valid endpointValue9172_valid endpointPass9171_4
private theorem n9171_0_0j10 : SpanFeatureComponent (atomOwner ⟨9171,by decide⟩) 135 (⟨276503,409600,by decide,by decide⟩ : ℚ) (⟨95560783,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9171_valid endpointValue9172_valid endpointPass9171_10
theorem atomReplay9171 : Numerics.SpanFeatureBounds (atomOwner ⟨9171,by decide⟩) (atomSpan ⟨9171,by decide⟩) (atomLeft ⟨9171,by decide⟩) (atomRight ⟨9171,by decide⟩) := by
  have hs : atomSpan ⟨9171,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9171,by decide⟩ = (⟨276503,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9171,by decide⟩ = (⟨95560783,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9171_0_0j0
  · exact n9171_0_0j1
  · exact n9171_0_0j2
  · exact n9171_0_0j3
  · exact n9171_0_0j4
  · exact n9171_0_0j5
  · exact n9171_0_0j6
  · exact n9171_0_0j7
  · exact n9171_0_0j8
  · exact n9171_0_0j9
  · exact n9171_0_0j10
private theorem n9172_0_0j0 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t0
private theorem n9172_0_0j1 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t1
private theorem n9172_0_0j2 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t2
private theorem n9172_0_0j3 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t3
private theorem n9172_0_0j5 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t5
private theorem n9172_0_0j6 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9172_0_0v (fun _ => activeSpan135) n9172_0_0t6
private theorem n9172_0_0j7 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t7
private theorem n9172_0_0j8 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t8
private theorem n9172_0_0j9 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9172_0_0v (by simp) n9172_0_0t9
private theorem n9172_0_0j4 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9172_valid endpointValue9173_valid endpointPass9172_4
private theorem n9172_0_0j10 : SpanFeatureComponent (atomOwner ⟨9172,by decide⟩) 135 (⟨95560783,141557760,by decide,by decide⟩ : ℚ) (⟨59726393,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9172_valid endpointValue9173_valid endpointPass9172_10
theorem atomReplay9172 : Numerics.SpanFeatureBounds (atomOwner ⟨9172,by decide⟩) (atomSpan ⟨9172,by decide⟩) (atomLeft ⟨9172,by decide⟩) (atomRight ⟨9172,by decide⟩) := by
  have hs : atomSpan ⟨9172,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9172,by decide⟩ = (⟨95560783,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9172,by decide⟩ = (⟨59726393,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9172_0_0j0
  · exact n9172_0_0j1
  · exact n9172_0_0j2
  · exact n9172_0_0j3
  · exact n9172_0_0j4
  · exact n9172_0_0j5
  · exact n9172_0_0j6
  · exact n9172_0_0j7
  · exact n9172_0_0j8
  · exact n9172_0_0j9
  · exact n9172_0_0j10
private theorem n9173_0_0j0 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t0
private theorem n9173_0_0j1 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t1
private theorem n9173_0_0j2 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t2
private theorem n9173_0_0j3 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t3
private theorem n9173_0_0j5 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t5
private theorem n9173_0_0j6 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9173_0_0v (fun _ => activeSpan135) n9173_0_0t6
private theorem n9173_0_0j7 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t7
private theorem n9173_0_0j8 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t8
private theorem n9173_0_0j9 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9173_0_0v (by simp) n9173_0_0t9
private theorem n9173_0_0j4 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9173_valid endpointValue9174_valid endpointPass9173_4
private theorem n9173_0_0j10 : SpanFeatureComponent (atomOwner ⟨9173,by decide⟩) 135 (⟨59726393,88473600,by decide,by decide⟩ : ℚ) (⟨3539399,5242880,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9173_valid endpointValue9174_valid endpointPass9173_10
theorem atomReplay9173 : Numerics.SpanFeatureBounds (atomOwner ⟨9173,by decide⟩) (atomSpan ⟨9173,by decide⟩) (atomLeft ⟨9173,by decide⟩) (atomRight ⟨9173,by decide⟩) := by
  have hs : atomSpan ⟨9173,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9173,by decide⟩ = (⟨59726393,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9173,by decide⟩ = (⟨3539399,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9173_0_0j0
  · exact n9173_0_0j1
  · exact n9173_0_0j2
  · exact n9173_0_0j3
  · exact n9173_0_0j4
  · exact n9173_0_0j5
  · exact n9173_0_0j6
  · exact n9173_0_0j7
  · exact n9173_0_0j8
  · exact n9173_0_0j9
  · exact n9173_0_0j10
private theorem n9174_0_0j0 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t0
private theorem n9174_0_0j1 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t1
private theorem n9174_0_0j2 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t2
private theorem n9174_0_0j3 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t3
private theorem n9174_0_0j5 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t5
private theorem n9174_0_0j6 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9174_0_0v (fun _ => activeSpan135) n9174_0_0t6
private theorem n9174_0_0j7 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t7
private theorem n9174_0_0j8 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t8
private theorem n9174_0_0j9 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9174_0_0v (by simp) n9174_0_0t9
private theorem n9174_0_0j4 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9174_valid endpointValue9175_valid endpointPass9174_4
private theorem n9174_0_0j10 : SpanFeatureComponent (atomOwner ⟨9174,by decide⟩) 135 (⟨3539399,5242880,by decide,by decide⟩ : ℚ) (⟨116657,172800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9174_valid endpointValue9175_valid endpointPass9174_10
theorem atomReplay9174 : Numerics.SpanFeatureBounds (atomOwner ⟨9174,by decide⟩) (atomSpan ⟨9174,by decide⟩) (atomLeft ⟨9174,by decide⟩) (atomRight ⟨9174,by decide⟩) := by
  have hs : atomSpan ⟨9174,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9174,by decide⟩ = (⟨3539399,5242880,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9174,by decide⟩ = (⟨116657,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9174_0_0j0
  · exact n9174_0_0j1
  · exact n9174_0_0j2
  · exact n9174_0_0j3
  · exact n9174_0_0j4
  · exact n9174_0_0j5
  · exact n9174_0_0j6
  · exact n9174_0_0j7
  · exact n9174_0_0j8
  · exact n9174_0_0j9
  · exact n9174_0_0j10
private theorem n9175_0_0j0 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t0
private theorem n9175_0_0j1 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t1
private theorem n9175_0_0j2 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t2
private theorem n9175_0_0j3 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t3
private theorem n9175_0_0j5 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t5
private theorem n9175_0_0j6 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9175_0_0v (fun _ => activeSpan135) n9175_0_0t6
private theorem n9175_0_0j7 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t7
private theorem n9175_0_0j8 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t8
private theorem n9175_0_0j9 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9175_0_0v (by simp) n9175_0_0t9
private theorem n9175_0_0j4 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9175_valid endpointValue9176_valid endpointPass9175_4
private theorem n9175_0_0j10 : SpanFeatureComponent (atomOwner ⟨9175,by decide⟩) 135 (⟨116657,172800,by decide,by decide⟩ : ℚ) (⟨477835759,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9175_valid endpointValue9176_valid endpointPass9175_10
theorem atomReplay9175 : Numerics.SpanFeatureBounds (atomOwner ⟨9175,by decide⟩) (atomSpan ⟨9175,by decide⟩) (atomLeft ⟨9175,by decide⟩) (atomRight ⟨9175,by decide⟩) := by
  have hs : atomSpan ⟨9175,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9175,by decide⟩ = (⟨116657,172800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9175,by decide⟩ = (⟨477835759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9175_0_0j0
  · exact n9175_0_0j1
  · exact n9175_0_0j2
  · exact n9175_0_0j3
  · exact n9175_0_0j4
  · exact n9175_0_0j5
  · exact n9175_0_0j6
  · exact n9175_0_0j7
  · exact n9175_0_0j8
  · exact n9175_0_0j9
  · exact n9175_0_0j10
private theorem n9176_0_0j0 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t0
private theorem n9176_0_0j1 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t1
private theorem n9176_0_0j2 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t2
private theorem n9176_0_0j3 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t3
private theorem n9176_0_0j5 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t5
private theorem n9176_0_0j6 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9176_0_0v (fun _ => activeSpan135) n9176_0_0t6
private theorem n9176_0_0j7 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t7
private theorem n9176_0_0j8 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t8
private theorem n9176_0_0j9 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9176_0_0v (by simp) n9176_0_0t9
private theorem n9176_0_0j4 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9176_valid endpointValue9177_valid endpointPass9176_4
private theorem n9176_0_0j10 : SpanFeatureComponent (atomOwner ⟨9176,by decide⟩) 135 (⟨477835759,707788800,by decide,by decide⟩ : ℚ) (⟨442449,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9176_valid endpointValue9177_valid endpointPass9176_10
theorem atomReplay9176 : Numerics.SpanFeatureBounds (atomOwner ⟨9176,by decide⟩) (atomSpan ⟨9176,by decide⟩) (atomLeft ⟨9176,by decide⟩) (atomRight ⟨9176,by decide⟩) := by
  have hs : atomSpan ⟨9176,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9176,by decide⟩ = (⟨477835759,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9176,by decide⟩ = (⟨442449,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9176_0_0j0
  · exact n9176_0_0j1
  · exact n9176_0_0j2
  · exact n9176_0_0j3
  · exact n9176_0_0j4
  · exact n9176_0_0j5
  · exact n9176_0_0j6
  · exact n9176_0_0j7
  · exact n9176_0_0j8
  · exact n9176_0_0j9
  · exact n9176_0_0j10
private theorem n9177_0_0j0 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t0
private theorem n9177_0_0j1 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t1
private theorem n9177_0_0j2 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t2
private theorem n9177_0_0j3 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t3
private theorem n9177_0_0j5 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t5
private theorem n9177_0_0j6 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9177_0_0v (fun _ => activeSpan135) n9177_0_0t6
private theorem n9177_0_0j7 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t7
private theorem n9177_0_0j8 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t8
private theorem n9177_0_0j9 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9177_0_0v (by simp) n9177_0_0t9
private theorem n9177_0_0j4 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9177_valid endpointValue9178_valid endpointPass9177_4
private theorem n9177_0_0j10 : SpanFeatureComponent (atomOwner ⟨9177,by decide⟩) 135 (⟨442449,655360,by decide,by decide⟩ : ℚ) (⟨477854549,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9177_valid endpointValue9178_valid endpointPass9177_10
theorem atomReplay9177 : Numerics.SpanFeatureBounds (atomOwner ⟨9177,by decide⟩) (atomSpan ⟨9177,by decide⟩) (atomLeft ⟨9177,by decide⟩) (atomRight ⟨9177,by decide⟩) := by
  have hs : atomSpan ⟨9177,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9177,by decide⟩ = (⟨442449,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9177,by decide⟩ = (⟨477854549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9177_0_0j0
  · exact n9177_0_0j1
  · exact n9177_0_0j2
  · exact n9177_0_0j3
  · exact n9177_0_0j4
  · exact n9177_0_0j5
  · exact n9177_0_0j6
  · exact n9177_0_0j7
  · exact n9177_0_0j8
  · exact n9177_0_0j9
  · exact n9177_0_0j10
private theorem n9178_0_0j0 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t0
private theorem n9178_0_0j1 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t1
private theorem n9178_0_0j2 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t2
private theorem n9178_0_0j3 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t3
private theorem n9178_0_0j5 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t5
private theorem n9178_0_0j6 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9178_0_0v (fun _ => activeSpan135) n9178_0_0t6
private theorem n9178_0_0j7 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t7
private theorem n9178_0_0j8 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t8
private theorem n9178_0_0j9 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9178_0_0v (by simp) n9178_0_0t9
private theorem n9178_0_0j4 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9178_valid endpointValue9179_valid endpointPass9178_4
private theorem n9178_0_0j10 : SpanFeatureComponent (atomOwner ⟨9178,by decide⟩) 135 (⟨477854549,707788800,by decide,by decide⟩ : ℚ) (⟨1493327,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9178_valid endpointValue9179_valid endpointPass9178_10
theorem atomReplay9178 : Numerics.SpanFeatureBounds (atomOwner ⟨9178,by decide⟩) (atomSpan ⟨9178,by decide⟩) (atomLeft ⟨9178,by decide⟩) (atomRight ⟨9178,by decide⟩) := by
  have hs : atomSpan ⟨9178,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9178,by decide⟩ = (⟨477854549,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9178,by decide⟩ = (⟨1493327,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9178_0_0j0
  · exact n9178_0_0j1
  · exact n9178_0_0j2
  · exact n9178_0_0j3
  · exact n9178_0_0j4
  · exact n9178_0_0j5
  · exact n9178_0_0j6
  · exact n9178_0_0j7
  · exact n9178_0_0j8
  · exact n9178_0_0j9
  · exact n9178_0_0j10
private theorem n9179_0_0j0 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t0
private theorem n9179_0_0j1 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t1
private theorem n9179_0_0j2 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t2
private theorem n9179_0_0j3 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t3
private theorem n9179_0_0j5 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t5
private theorem n9179_0_0j6 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9179_0_0v (fun _ => activeSpan135) n9179_0_0t6
private theorem n9179_0_0j7 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t7
private theorem n9179_0_0j8 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t8
private theorem n9179_0_0j9 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9179_0_0v (by simp) n9179_0_0t9
private theorem n9179_0_0j4 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9179_valid endpointValue9180_valid endpointPass9179_4
private theorem n9179_0_0j10 : SpanFeatureComponent (atomOwner ⟨9179,by decide⟩) 135 (⟨1493327,2211840,by decide,by decide⟩ : ℚ) (⟨17699081,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9179_valid endpointValue9180_valid endpointPass9179_10
theorem atomReplay9179 : Numerics.SpanFeatureBounds (atomOwner ⟨9179,by decide⟩) (atomSpan ⟨9179,by decide⟩) (atomLeft ⟨9179,by decide⟩) (atomRight ⟨9179,by decide⟩) := by
  have hs : atomSpan ⟨9179,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9179,by decide⟩ = (⟨1493327,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9179,by decide⟩ = (⟨17699081,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9179_0_0j0
  · exact n9179_0_0j1
  · exact n9179_0_0j2
  · exact n9179_0_0j3
  · exact n9179_0_0j4
  · exact n9179_0_0j5
  · exact n9179_0_0j6
  · exact n9179_0_0j7
  · exact n9179_0_0j8
  · exact n9179_0_0j9
  · exact n9179_0_0j10
private theorem n9180_0_0j0 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t0
private theorem n9180_0_0j1 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t1
private theorem n9180_0_0j2 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t2
private theorem n9180_0_0j3 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t3
private theorem n9180_0_0j5 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t5
private theorem n9180_0_0j6 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9180_0_0v (fun _ => activeSpan135) n9180_0_0t6
private theorem n9180_0_0j7 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t7
private theorem n9180_0_0j8 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t8
private theorem n9180_0_0j9 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9180_0_0v (by simp) n9180_0_0t9
private theorem n9180_0_0j4 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9180_valid endpointValue9181_valid endpointPass9180_4
private theorem n9180_0_0j10 : SpanFeatureComponent (atomOwner ⟨9180,by decide⟩) 135 (⟨17699081,26214400,by decide,by decide⟩ : ℚ) (⟨59735773,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9180_valid endpointValue9181_valid endpointPass9180_10
theorem atomReplay9180 : Numerics.SpanFeatureBounds (atomOwner ⟨9180,by decide⟩) (atomSpan ⟨9180,by decide⟩) (atomLeft ⟨9180,by decide⟩) (atomRight ⟨9180,by decide⟩) := by
  have hs : atomSpan ⟨9180,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9180,by decide⟩ = (⟨17699081,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9180,by decide⟩ = (⟨59735773,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9180_0_0j0
  · exact n9180_0_0j1
  · exact n9180_0_0j2
  · exact n9180_0_0j3
  · exact n9180_0_0j4
  · exact n9180_0_0j5
  · exact n9180_0_0j6
  · exact n9180_0_0j7
  · exact n9180_0_0j8
  · exact n9180_0_0j9
  · exact n9180_0_0j10
private theorem n9181_0_0j0 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t0
private theorem n9181_0_0j1 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t1
private theorem n9181_0_0j2 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t2
private theorem n9181_0_0j3 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t3
private theorem n9181_0_0j5 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t5
private theorem n9181_0_0j6 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9181_0_0v (fun _ => activeSpan135) n9181_0_0t6
private theorem n9181_0_0j7 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t7
private theorem n9181_0_0j8 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t8
private theorem n9181_0_0j9 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9181_0_0v (by simp) n9181_0_0t9
private theorem n9181_0_0j4 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9181_valid endpointValue9182_valid endpointPass9181_4
private theorem n9181_0_0j10 : SpanFeatureComponent (atomOwner ⟨9181,by decide⟩) 135 (⟨59735773,88473600,by decide,by decide⟩ : ℚ) (⟨19115905,28311552,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9181_valid endpointValue9182_valid endpointPass9181_10
theorem atomReplay9181 : Numerics.SpanFeatureBounds (atomOwner ⟨9181,by decide⟩) (atomSpan ⟨9181,by decide⟩) (atomLeft ⟨9181,by decide⟩) (atomRight ⟨9181,by decide⟩) := by
  have hs : atomSpan ⟨9181,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9181,by decide⟩ = (⟨59735773,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9181,by decide⟩ = (⟨19115905,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9181_0_0j0
  · exact n9181_0_0j1
  · exact n9181_0_0j2
  · exact n9181_0_0j3
  · exact n9181_0_0j4
  · exact n9181_0_0j5
  · exact n9181_0_0j6
  · exact n9181_0_0j7
  · exact n9181_0_0j8
  · exact n9181_0_0j9
  · exact n9181_0_0j10
private theorem n9182_0_0j0 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t0
private theorem n9182_0_0j1 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t1
private theorem n9182_0_0j2 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t2
private theorem n9182_0_0j3 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t3
private theorem n9182_0_0j5 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t5
private theorem n9182_0_0j6 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9182_0_0v (fun _ => activeSpan135) n9182_0_0t6
private theorem n9182_0_0j7 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t7
private theorem n9182_0_0j8 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t8
private theorem n9182_0_0j9 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9182_0_0v (by simp) n9182_0_0t9
private theorem n9182_0_0j4 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9182_valid endpointValue9183_valid endpointPass9182_4
private theorem n9182_0_0j10 : SpanFeatureComponent (atomOwner ⟨9182,by decide⟩) 135 (⟨19115905,28311552,by decide,by decide⟩ : ℚ) (⟨34571,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9182_valid endpointValue9183_valid endpointPass9182_10
theorem atomReplay9182 : Numerics.SpanFeatureBounds (atomOwner ⟨9182,by decide⟩) (atomSpan ⟨9182,by decide⟩) (atomLeft ⟨9182,by decide⟩) (atomRight ⟨9182,by decide⟩) := by
  have hs : atomSpan ⟨9182,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9182,by decide⟩ = (⟨19115905,28311552,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9182,by decide⟩ = (⟨34571,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9182_0_0j0
  · exact n9182_0_0j1
  · exact n9182_0_0j2
  · exact n9182_0_0j3
  · exact n9182_0_0j4
  · exact n9182_0_0j5
  · exact n9182_0_0j6
  · exact n9182_0_0j7
  · exact n9182_0_0j8
  · exact n9182_0_0j9
  · exact n9182_0_0j10
private theorem n9183_0_0j0 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t0
private theorem n9183_0_0j1 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t1
private theorem n9183_0_0j2 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t2
private theorem n9183_0_0j3 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t3
private theorem n9183_0_0j5 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t5
private theorem n9183_0_0j6 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes135) n9183_0_0v (fun _ => activeSpan135) n9183_0_0t6
private theorem n9183_0_0j7 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t7
private theorem n9183_0_0j8 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t8
private theorem n9183_0_0j9 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n9183_0_0v (by simp) n9183_0_0t9
private theorem n9183_0_0j4 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion142.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue9183_valid endpointValue9184_valid endpointPass9183_4
private theorem n9183_0_0j10 : SpanFeatureComponent (atomOwner ⟨9183,by decide⟩) 135 (⟨34571,51200,by decide,by decide⟩ : ℚ) (⟨95584363,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion390.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue9183_valid endpointValue9184_valid endpointPass9183_10
theorem atomReplay9183 : Numerics.SpanFeatureBounds (atomOwner ⟨9183,by decide⟩) (atomSpan ⟨9183,by decide⟩) (atomLeft ⟨9183,by decide⟩) (atomRight ⟨9183,by decide⟩) := by
  have hs : atomSpan ⟨9183,by decide⟩ = 135 := by decide +kernel
  have hl : atomLeft ⟨9183,by decide⟩ = (⟨34571,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨9183,by decide⟩ = (⟨95584363,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n9183_0_0j0
  · exact n9183_0_0j1
  · exact n9183_0_0j2
  · exact n9183_0_0j3
  · exact n9183_0_0j4
  · exact n9183_0_0j5
  · exact n9183_0_0j6
  · exact n9183_0_0j7
  · exact n9183_0_0j8
  · exact n9183_0_0j9
  · exact n9183_0_0j10

theorem replayPart286 : CoversIndices AtomReplayed 9152 9184 := by
  refine coversIndices_of_fin (P := AtomReplayed) 9152 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay9152
  · intro h
    exact atomReplay9153
  · intro h
    exact atomReplay9154
  · intro h
    exact atomReplay9155
  · intro h
    exact atomReplay9156
  · intro h
    exact atomReplay9157
  · intro h
    exact atomReplay9158
  · intro h
    exact atomReplay9159
  · intro h
    exact atomReplay9160
  · intro h
    exact atomReplay9161
  · intro h
    exact atomReplay9162
  · intro h
    exact atomReplay9163
  · intro h
    exact atomReplay9164
  · intro h
    exact atomReplay9165
  · intro h
    exact atomReplay9166
  · intro h
    exact atomReplay9167
  · intro h
    exact atomReplay9168
  · intro h
    exact atomReplay9169
  · intro h
    exact atomReplay9170
  · intro h
    exact atomReplay9171
  · intro h
    exact atomReplay9172
  · intro h
    exact atomReplay9173
  · intro h
    exact atomReplay9174
  · intro h
    exact atomReplay9175
  · intro h
    exact atomReplay9176
  · intro h
    exact atomReplay9177
  · intro h
    exact atomReplay9178
  · intro h
    exact atomReplay9179
  · intro h
    exact atomReplay9180
  · intro h
    exact atomReplay9181
  · intro h
    exact atomReplay9182
  · intro h
    exact atomReplay9183
end Frankl.CertificateFeature
