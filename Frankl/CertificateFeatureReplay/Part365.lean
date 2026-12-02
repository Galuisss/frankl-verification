import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part365
import Frankl.CertificateFeatureReplay.Part363
import Frankl.CertificateActiveSets.Part035
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part019
import Frankl.CertificateDerivativeRegions.Part038
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n11680_0_0j0 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t0
private theorem n11680_0_0j1 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t1
private theorem n11680_0_0j2 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t2
private theorem n11680_0_0j3 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t3
private theorem n11680_0_0j5 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t5
private theorem n11680_0_0j6 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11680_0_0v (fun _ => activeSpan140) n11680_0_0t6
private theorem n11680_0_0j7 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t7
private theorem n11680_0_0j8 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t8
private theorem n11680_0_0j9 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11680_0_0v (by simp) n11680_0_0t9
private theorem n11680_0_0j4 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11680_valid endpointValue11681_valid endpointPass11680_4
private theorem n11680_0_0j10 : SpanFeatureComponent (atomOwner ⟨11680,by decide⟩) 140 (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) (⟨495549269,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11680_valid endpointValue11681_valid endpointPass11680_10
theorem atomReplay11680 : Numerics.SpanFeatureBounds (atomOwner ⟨11680,by decide⟩) (atomSpan ⟨11680,by decide⟩) (atomLeft ⟨11680,by decide⟩) (atomRight ⟨11680,by decide⟩) := by
  have hs : atomSpan ⟨11680,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11680,by decide⟩ = (⟨3964355171,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11680,by decide⟩ = (⟨495549269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11680_0_0j0
  · exact n11680_0_0j1
  · exact n11680_0_0j2
  · exact n11680_0_0j3
  · exact n11680_0_0j4
  · exact n11680_0_0j5
  · exact n11680_0_0j6
  · exact n11680_0_0j7
  · exact n11680_0_0j8
  · exact n11680_0_0j9
  · exact n11680_0_0j10
private theorem n11681_0_0j0 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t0
private theorem n11681_0_0j1 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t1
private theorem n11681_0_0j2 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t2
private theorem n11681_0_0j3 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t3
private theorem n11681_0_0j5 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t5
private theorem n11681_0_0j6 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11681_0_0v (fun _ => activeSpan140) n11681_0_0t6
private theorem n11681_0_0j7 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t7
private theorem n11681_0_0j8 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t8
private theorem n11681_0_0j9 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11681_0_0v (by simp) n11681_0_0t9
private theorem n11681_0_0j4 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11681_valid endpointValue11682_valid endpointPass11681_4
private theorem n11681_0_0j10 : SpanFeatureComponent (atomOwner ⟨11681,by decide⟩) 140 (⟨495549269,707788800,by decide,by decide⟩ : ℚ) (⟨146830891,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11681_valid endpointValue11682_valid endpointPass11681_10
theorem atomReplay11681 : Numerics.SpanFeatureBounds (atomOwner ⟨11681,by decide⟩) (atomSpan ⟨11681,by decide⟩) (atomLeft ⟨11681,by decide⟩) (atomRight ⟨11681,by decide⟩) := by
  have hs : atomSpan ⟨11681,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11681,by decide⟩ = (⟨495549269,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11681,by decide⟩ = (⟨146830891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11681_0_0j0
  · exact n11681_0_0j1
  · exact n11681_0_0j2
  · exact n11681_0_0j3
  · exact n11681_0_0j4
  · exact n11681_0_0j5
  · exact n11681_0_0j6
  · exact n11681_0_0j7
  · exact n11681_0_0j8
  · exact n11681_0_0j9
  · exact n11681_0_0j10
private theorem n11682_0_0j0 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t0
private theorem n11682_0_0j1 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t1
private theorem n11682_0_0j2 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t2
private theorem n11682_0_0j3 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t3
private theorem n11682_0_0j5 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t5
private theorem n11682_0_0j6 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11682_0_0v (fun _ => activeSpan140) n11682_0_0t6
private theorem n11682_0_0j7 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t7
private theorem n11682_0_0j8 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t8
private theorem n11682_0_0j9 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11682_0_0v (by simp) n11682_0_0t9
private theorem n11682_0_0j4 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11682_valid endpointValue11683_valid endpointPass11682_4
private theorem n11682_0_0j10 : SpanFeatureComponent (atomOwner ⟨11682,by decide⟩) 140 (⟨146830891,209715200,by decide,by decide⟩ : ℚ) (⟨1548623,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11682_valid endpointValue11683_valid endpointPass11682_10
theorem atomReplay11682 : Numerics.SpanFeatureBounds (atomOwner ⟨11682,by decide⟩) (atomSpan ⟨11682,by decide⟩) (atomLeft ⟨11682,by decide⟩) (atomRight ⟨11682,by decide⟩) := by
  have hs : atomSpan ⟨11682,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11682,by decide⟩ = (⟨146830891,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11682,by decide⟩ = (⟨1548623,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11682_0_0j0
  · exact n11682_0_0j1
  · exact n11682_0_0j2
  · exact n11682_0_0j3
  · exact n11682_0_0j4
  · exact n11682_0_0j5
  · exact n11682_0_0j6
  · exact n11682_0_0j7
  · exact n11682_0_0j8
  · exact n11682_0_0j9
  · exact n11682_0_0j10
private theorem n11683_0_0j0 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t0
private theorem n11683_0_0j1 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t1
private theorem n11683_0_0j2 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t2
private theorem n11683_0_0j3 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t3
private theorem n11683_0_0j5 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t5
private theorem n11683_0_0j6 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11683_0_0v (fun _ => activeSpan140) n11683_0_0t6
private theorem n11683_0_0j7 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t7
private theorem n11683_0_0j8 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t8
private theorem n11683_0_0j9 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11683_0_0v (by simp) n11683_0_0t9
private theorem n11683_0_0j4 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11683_valid endpointValue11684_valid endpointPass11683_4
private theorem n11683_0_0j10 : SpanFeatureComponent (atomOwner ⟨11683,by decide⟩) 140 (⟨1548623,2211840,by decide,by decide⟩ : ℚ) (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11683_valid endpointValue11684_valid endpointPass11683_10
theorem atomReplay11683 : Numerics.SpanFeatureBounds (atomOwner ⟨11683,by decide⟩) (atomSpan ⟨11683,by decide⟩) (atomLeft ⟨11683,by decide⟩) (atomRight ⟨11683,by decide⟩) := by
  have hs : atomSpan ⟨11683,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11683,by decide⟩ = (⟨1548623,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11683,by decide⟩ = (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11683_0_0j0
  · exact n11683_0_0j1
  · exact n11683_0_0j2
  · exact n11683_0_0j3
  · exact n11683_0_0j4
  · exact n11683_0_0j5
  · exact n11683_0_0j6
  · exact n11683_0_0j7
  · exact n11683_0_0j8
  · exact n11683_0_0j9
  · exact n11683_0_0j10
private theorem n11684_0_0j0 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t0
private theorem n11684_0_0j1 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t1
private theorem n11684_0_0j2 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t2
private theorem n11684_0_0j3 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t3
private theorem n11684_0_0j5 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t5
private theorem n11684_0_0j6 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11684_0_0v (fun _ => activeSpan140) n11684_0_0t6
private theorem n11684_0_0j7 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t7
private theorem n11684_0_0j8 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t8
private theorem n11684_0_0j9 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11684_0_0v (by simp) n11684_0_0t9
private theorem n11684_0_0j4 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11684_valid endpointValue11685_valid endpointPass11684_4
private theorem n11684_0_0j10 : SpanFeatureComponent (atomOwner ⟨11684,by decide⟩) 140 (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) (⟨18354441,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11684_valid endpointValue11685_valid endpointPass11684_10
theorem atomReplay11684 : Numerics.SpanFeatureBounds (atomOwner ⟨11684,by decide⟩) (atomSpan ⟨11684,by decide⟩) (atomLeft ⟨11684,by decide⟩) (atomRight ⟨11684,by decide⟩) := by
  have hs : atomSpan ⟨11684,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11684,by decide⟩ = (⟨792903323,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11684,by decide⟩ = (⟨18354441,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11684_0_0j0
  · exact n11684_0_0j1
  · exact n11684_0_0j2
  · exact n11684_0_0j3
  · exact n11684_0_0j4
  · exact n11684_0_0j5
  · exact n11684_0_0j6
  · exact n11684_0_0j7
  · exact n11684_0_0j8
  · exact n11684_0_0j9
  · exact n11684_0_0j10
private theorem n11685_0_0j0 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t0
private theorem n11685_0_0j1 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t1
private theorem n11685_0_0j2 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t2
private theorem n11685_0_0j3 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t3
private theorem n11685_0_0j5 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t5
private theorem n11685_0_0j6 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11685_0_0v (fun _ => activeSpan140) n11685_0_0t6
private theorem n11685_0_0j7 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t7
private theorem n11685_0_0j8 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t8
private theorem n11685_0_0j9 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11685_0_0v (by simp) n11685_0_0t9
private theorem n11685_0_0j4 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11685_valid endpointValue11686_valid endpointPass11685_4
private theorem n11685_0_0j10 : SpanFeatureComponent (atomOwner ⟨11685,by decide⟩) 140 (⟨18354441,26214400,by decide,by decide⟩ : ℚ) (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11685_valid endpointValue11686_valid endpointPass11685_10
theorem atomReplay11685 : Numerics.SpanFeatureBounds (atomOwner ⟨11685,by decide⟩) (atomSpan ⟨11685,by decide⟩) (atomLeft ⟨11685,by decide⟩) (atomRight ⟨11685,by decide⟩) := by
  have hs : atomSpan ⟨11685,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11685,by decide⟩ = (⟨18354441,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11685,by decide⟩ = (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11685_0_0j0
  · exact n11685_0_0j1
  · exact n11685_0_0j2
  · exact n11685_0_0j3
  · exact n11685_0_0j4
  · exact n11685_0_0j5
  · exact n11685_0_0j6
  · exact n11685_0_0j7
  · exact n11685_0_0j8
  · exact n11685_0_0j9
  · exact n11685_0_0j10
private theorem n11686_0_0j0 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t0
private theorem n11686_0_0j1 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t1
private theorem n11686_0_0j2 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t2
private theorem n11686_0_0j3 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t3
private theorem n11686_0_0j5 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t5
private theorem n11686_0_0j6 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11686_0_0v (fun _ => activeSpan140) n11686_0_0t6
private theorem n11686_0_0j7 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t7
private theorem n11686_0_0j8 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t8
private theorem n11686_0_0j9 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11686_0_0v (by simp) n11686_0_0t9
private theorem n11686_0_0j4 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11686_valid endpointValue11687_valid endpointPass11686_4
private theorem n11686_0_0j10 : SpanFeatureComponent (atomOwner ⟨11686,by decide⟩) 140 (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) (⟨61947613,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11686_valid endpointValue11687_valid endpointPass11686_10
theorem atomReplay11686 : Numerics.SpanFeatureBounds (atomOwner ⟨11686,by decide⟩) (atomSpan ⟨11686,by decide⟩) (atomLeft ⟨11686,by decide⟩) (atomRight ⟨11686,by decide⟩) := by
  have hs : atomSpan ⟨11686,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11686,by decide⟩ = (⟨3964602797,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11686,by decide⟩ = (⟨61947613,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11686_0_0j0
  · exact n11686_0_0j1
  · exact n11686_0_0j2
  · exact n11686_0_0j3
  · exact n11686_0_0j4
  · exact n11686_0_0j5
  · exact n11686_0_0j6
  · exact n11686_0_0j7
  · exact n11686_0_0j8
  · exact n11686_0_0j9
  · exact n11686_0_0j10
private theorem n11687_0_0j0 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t0
private theorem n11687_0_0j1 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t1
private theorem n11687_0_0j2 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t2
private theorem n11687_0_0j3 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t3
private theorem n11687_0_0j5 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t5
private theorem n11687_0_0j6 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11687_0_0v (fun _ => activeSpan140) n11687_0_0t6
private theorem n11687_0_0j7 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t7
private theorem n11687_0_0j8 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t8
private theorem n11687_0_0j9 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11687_0_0v (by simp) n11687_0_0t9
private theorem n11687_0_0j4 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11687_valid endpointValue11688_valid endpointPass11687_4
private theorem n11687_0_0j10 : SpanFeatureComponent (atomOwner ⟨11687,by decide⟩) 140 (⟨61947613,88473600,by decide,by decide⟩ : ℚ) (⟨29368093,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11687_valid endpointValue11688_valid endpointPass11687_10
theorem atomReplay11687 : Numerics.SpanFeatureBounds (atomOwner ⟨11687,by decide⟩) (atomSpan ⟨11687,by decide⟩) (atomLeft ⟨11687,by decide⟩) (atomRight ⟨11687,by decide⟩) := by
  have hs : atomSpan ⟨11687,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11687,by decide⟩ = (⟨61947613,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11687,by decide⟩ = (⟨29368093,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11687_0_0j0
  · exact n11687_0_0j1
  · exact n11687_0_0j2
  · exact n11687_0_0j3
  · exact n11687_0_0j4
  · exact n11687_0_0j5
  · exact n11687_0_0j6
  · exact n11687_0_0j7
  · exact n11687_0_0j8
  · exact n11687_0_0j9
  · exact n11687_0_0j10
private theorem n11688_0_0j0 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t0
private theorem n11688_0_0j1 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t1
private theorem n11688_0_0j2 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t2
private theorem n11688_0_0j3 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t3
private theorem n11688_0_0j5 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t5
private theorem n11688_0_0j6 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11688_0_0v (fun _ => activeSpan140) n11688_0_0t6
private theorem n11688_0_0j7 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t7
private theorem n11688_0_0j8 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t8
private theorem n11688_0_0j9 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11688_0_0v (by simp) n11688_0_0t9
private theorem n11688_0_0j4 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11688_valid endpointValue11689_valid endpointPass11688_4
private theorem n11688_0_0j10 : SpanFeatureComponent (atomOwner ⟨11688,by decide⟩) 140 (⟨29368093,41943040,by decide,by decide⟩ : ℚ) (⟨99118469,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11688_valid endpointValue11689_valid endpointPass11688_10
theorem atomReplay11688 : Numerics.SpanFeatureBounds (atomOwner ⟨11688,by decide⟩) (atomSpan ⟨11688,by decide⟩) (atomLeft ⟨11688,by decide⟩) (atomRight ⟨11688,by decide⟩) := by
  have hs : atomSpan ⟨11688,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11688,by decide⟩ = (⟨29368093,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11688,by decide⟩ = (⟨99118469,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11688_0_0j0
  · exact n11688_0_0j1
  · exact n11688_0_0j2
  · exact n11688_0_0j3
  · exact n11688_0_0j4
  · exact n11688_0_0j5
  · exact n11688_0_0j6
  · exact n11688_0_0j7
  · exact n11688_0_0j8
  · exact n11688_0_0j9
  · exact n11688_0_0j10
private theorem n11689_0_0j0 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t0
private theorem n11689_0_0j1 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t1
private theorem n11689_0_0j2 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t2
private theorem n11689_0_0j3 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t3
private theorem n11689_0_0j5 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t5
private theorem n11689_0_0j6 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11689_0_0v (fun _ => activeSpan140) n11689_0_0t6
private theorem n11689_0_0j7 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t7
private theorem n11689_0_0j8 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t8
private theorem n11689_0_0j9 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11689_0_0v (by simp) n11689_0_0t9
private theorem n11689_0_0j4 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11689_valid endpointValue11690_valid endpointPass11689_4
private theorem n11689_0_0j10 : SpanFeatureComponent (atomOwner ⟨11689,by decide⟩) 140 (⟨99118469,141557760,by decide,by decide⟩ : ℚ) (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11689_valid endpointValue11690_valid endpointPass11689_10
theorem atomReplay11689 : Numerics.SpanFeatureBounds (atomOwner ⟨11689,by decide⟩) (atomSpan ⟨11689,by decide⟩) (atomLeft ⟨11689,by decide⟩) (atomRight ⟨11689,by decide⟩) := by
  have hs : atomSpan ⟨11689,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11689,by decide⟩ = (⟨99118469,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11689,by decide⟩ = (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11689_0_0j0
  · exact n11689_0_0j1
  · exact n11689_0_0j2
  · exact n11689_0_0j3
  · exact n11689_0_0j4
  · exact n11689_0_0j5
  · exact n11689_0_0j6
  · exact n11689_0_0j7
  · exact n11689_0_0j8
  · exact n11689_0_0j9
  · exact n11689_0_0j10
private theorem n11690_0_0j0 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t0
private theorem n11690_0_0j1 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t1
private theorem n11690_0_0j2 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t2
private theorem n11690_0_0j3 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t3
private theorem n11690_0_0j5 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t5
private theorem n11690_0_0j6 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11690_0_0v (fun _ => activeSpan140) n11690_0_0t6
private theorem n11690_0_0j7 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t7
private theorem n11690_0_0j8 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t8
private theorem n11690_0_0j9 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11690_0_0v (by simp) n11690_0_0t9
private theorem n11690_0_0j4 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11690_valid endpointValue11691_valid endpointPass11690_4
private theorem n11690_0_0j10 : SpanFeatureComponent (atomOwner ⟨11690,by decide⟩) 140 (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) (⟨35851,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11690_valid endpointValue11691_valid endpointPass11690_10
theorem atomReplay11690 : Numerics.SpanFeatureBounds (atomOwner ⟨11690,by decide⟩) (atomSpan ⟨11690,by decide⟩) (atomLeft ⟨11690,by decide⟩) (atomRight ⟨11690,by decide⟩) := by
  have hs : atomSpan ⟨11690,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11690,by decide⟩ = (⟨3964785841,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11690,by decide⟩ = (⟨35851,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11690_0_0j0
  · exact n11690_0_0j1
  · exact n11690_0_0j2
  · exact n11690_0_0j3
  · exact n11690_0_0j4
  · exact n11690_0_0j5
  · exact n11690_0_0j6
  · exact n11690_0_0j7
  · exact n11690_0_0j8
  · exact n11690_0_0j9
  · exact n11690_0_0j10
private theorem n11691_0_0j0 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t0
private theorem n11691_0_0j1 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t1
private theorem n11691_0_0j2 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t2
private theorem n11691_0_0j3 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t3
private theorem n11691_0_0j5 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t5
private theorem n11691_0_0j6 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11691_0_0v (fun _ => activeSpan140) n11691_0_0t6
private theorem n11691_0_0j7 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t7
private theorem n11691_0_0j8 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t8
private theorem n11691_0_0j9 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11691_0_0v (by simp) n11691_0_0t9
private theorem n11691_0_0j4 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11691_valid endpointValue11692_valid endpointPass11691_4
private theorem n11691_0_0j10 : SpanFeatureComponent (atomOwner ⟨11691,by decide⟩) 140 (⟨35851,51200,by decide,by decide⟩ : ℚ) (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11691_valid endpointValue11692_valid endpointPass11691_10
theorem atomReplay11691 : Numerics.SpanFeatureBounds (atomOwner ⟨11691,by decide⟩) (atomSpan ⟨11691,by decide⟩) (atomLeft ⟨11691,by decide⟩) (atomRight ⟨11691,by decide⟩) := by
  have hs : atomSpan ⟨11691,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11691,by decide⟩ = (⟨35851,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11691,by decide⟩ = (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11691_0_0j0
  · exact n11691_0_0j1
  · exact n11691_0_0j2
  · exact n11691_0_0j3
  · exact n11691_0_0j4
  · exact n11691_0_0j5
  · exact n11691_0_0j6
  · exact n11691_0_0j7
  · exact n11691_0_0j8
  · exact n11691_0_0j9
  · exact n11691_0_0j10
private theorem n11692_0_0j0 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t0
private theorem n11692_0_0j1 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t1
private theorem n11692_0_0j2 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t2
private theorem n11692_0_0j3 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t3
private theorem n11692_0_0j5 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t5
private theorem n11692_0_0j6 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11692_0_0v (fun _ => activeSpan140) n11692_0_0t6
private theorem n11692_0_0j7 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t7
private theorem n11692_0_0j8 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t8
private theorem n11692_0_0j9 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11692_0_0v (by simp) n11692_0_0t9
private theorem n11692_0_0j4 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11692_valid endpointValue11693_valid endpointPass11692_4
private theorem n11692_0_0j10 : SpanFeatureComponent (atomOwner ⟨11692,by decide⟩) 140 (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) (⟨99123307,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11692_valid endpointValue11693_valid endpointPass11692_10
theorem atomReplay11692 : Numerics.SpanFeatureBounds (atomOwner ⟨11692,by decide⟩) (atomSpan ⟨11692,by decide⟩) (atomLeft ⟨11692,by decide⟩) (atomRight ⟨11692,by decide⟩) := by
  have hs : atomSpan ⟨11692,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11692,by decide⟩ = (⟨3964882607,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11692,by decide⟩ = (⟨99123307,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11692_0_0j0
  · exact n11692_0_0j1
  · exact n11692_0_0j2
  · exact n11692_0_0j3
  · exact n11692_0_0j4
  · exact n11692_0_0j5
  · exact n11692_0_0j6
  · exact n11692_0_0j7
  · exact n11692_0_0j8
  · exact n11692_0_0j9
  · exact n11692_0_0j10
private theorem n11693_0_0j0 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t0
private theorem n11693_0_0j1 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t1
private theorem n11693_0_0j2 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t2
private theorem n11693_0_0j3 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t3
private theorem n11693_0_0j5 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t5
private theorem n11693_0_0j6 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11693_0_0v (fun _ => activeSpan140) n11693_0_0t6
private theorem n11693_0_0j7 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t7
private theorem n11693_0_0j8 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t8
private theorem n11693_0_0j9 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11693_0_0v (by simp) n11693_0_0t9
private theorem n11693_0_0j4 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11693_valid endpointValue11694_valid endpointPass11693_4
private theorem n11693_0_0j10 : SpanFeatureComponent (atomOwner ⟨11693,by decide⟩) 140 (⟨99123307,141557760,by decide,by decide⟩ : ℚ) (⟨29370243,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11693_valid endpointValue11694_valid endpointPass11693_10
theorem atomReplay11693 : Numerics.SpanFeatureBounds (atomOwner ⟨11693,by decide⟩) (atomSpan ⟨11693,by decide⟩) (atomLeft ⟨11693,by decide⟩) (atomRight ⟨11693,by decide⟩) := by
  have hs : atomSpan ⟨11693,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11693,by decide⟩ = (⟨99123307,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11693,by decide⟩ = (⟨29370243,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11693_0_0j0
  · exact n11693_0_0j1
  · exact n11693_0_0j2
  · exact n11693_0_0j3
  · exact n11693_0_0j4
  · exact n11693_0_0j5
  · exact n11693_0_0j6
  · exact n11693_0_0j7
  · exact n11693_0_0j8
  · exact n11693_0_0j9
  · exact n11693_0_0j10
private theorem n11694_0_0j0 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t0
private theorem n11694_0_0j1 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t1
private theorem n11694_0_0j2 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t2
private theorem n11694_0_0j3 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t3
private theorem n11694_0_0j5 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t5
private theorem n11694_0_0j6 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11694_0_0v (fun _ => activeSpan140) n11694_0_0t6
private theorem n11694_0_0j7 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t7
private theorem n11694_0_0j8 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t8
private theorem n11694_0_0j9 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11694_0_0v (by simp) n11694_0_0t9
private theorem n11694_0_0j4 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11694_valid endpointValue11695_valid endpointPass11694_4
private theorem n11694_0_0j10 : SpanFeatureComponent (atomOwner ⟨11694,by decide⟩) 140 (⟨29370243,41943040,by decide,by decide⟩ : ℚ) (⟨61953659,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11694_valid endpointValue11695_valid endpointPass11694_10
theorem atomReplay11694 : Numerics.SpanFeatureBounds (atomOwner ⟨11694,by decide⟩) (atomSpan ⟨11694,by decide⟩) (atomLeft ⟨11694,by decide⟩) (atomRight ⟨11694,by decide⟩) := by
  have hs : atomSpan ⟨11694,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11694,by decide⟩ = (⟨29370243,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11694,by decide⟩ = (⟨61953659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11694_0_0j0
  · exact n11694_0_0j1
  · exact n11694_0_0j2
  · exact n11694_0_0j3
  · exact n11694_0_0j4
  · exact n11694_0_0j5
  · exact n11694_0_0j6
  · exact n11694_0_0j7
  · exact n11694_0_0j8
  · exact n11694_0_0j9
  · exact n11694_0_0j10
private theorem n11695_0_0j0 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t0
private theorem n11695_0_0j1 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t1
private theorem n11695_0_0j2 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t2
private theorem n11695_0_0j3 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t3
private theorem n11695_0_0j5 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t5
private theorem n11695_0_0j6 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11695_0_0v (fun _ => activeSpan140) n11695_0_0t6
private theorem n11695_0_0j7 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t7
private theorem n11695_0_0j8 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t8
private theorem n11695_0_0j9 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11695_0_0v (by simp) n11695_0_0t9
private theorem n11695_0_0j4 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11695_valid endpointValue11696_valid endpointPass11695_4
private theorem n11695_0_0j10 : SpanFeatureComponent (atomOwner ⟨11695,by decide⟩) 140 (⟨61953659,88473600,by decide,by decide⟩ : ℚ) (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11695_valid endpointValue11696_valid endpointPass11695_10
theorem atomReplay11695 : Numerics.SpanFeatureBounds (atomOwner ⟨11695,by decide⟩) (atomSpan ⟨11695,by decide⟩) (atomLeft ⟨11695,by decide⟩) (atomRight ⟨11695,by decide⟩) := by
  have hs : atomSpan ⟨11695,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11695,by decide⟩ = (⟨61953659,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11695,by decide⟩ = (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11695_0_0j0
  · exact n11695_0_0j1
  · exact n11695_0_0j2
  · exact n11695_0_0j3
  · exact n11695_0_0j4
  · exact n11695_0_0j5
  · exact n11695_0_0j6
  · exact n11695_0_0j7
  · exact n11695_0_0j8
  · exact n11695_0_0j9
  · exact n11695_0_0j10
private theorem n11696_0_0j0 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t0
private theorem n11696_0_0j1 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t1
private theorem n11696_0_0j2 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t2
private theorem n11696_0_0j3 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t3
private theorem n11696_0_0j5 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t5
private theorem n11696_0_0j6 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11696_0_0v (fun _ => activeSpan140) n11696_0_0t6
private theorem n11696_0_0j7 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t7
private theorem n11696_0_0j8 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t8
private theorem n11696_0_0j9 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11696_0_0v (by simp) n11696_0_0t9
private theorem n11696_0_0j4 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11696_valid endpointValue11697_valid endpointPass11696_4
private theorem n11696_0_0j10 : SpanFeatureComponent (atomOwner ⟨11696,by decide⟩) 140 (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) (⟨18357127,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11696_valid endpointValue11697_valid endpointPass11696_10
theorem atomReplay11696 : Numerics.SpanFeatureBounds (atomOwner ⟨11696,by decide⟩) (atomSpan ⟨11696,by decide⟩) (atomLeft ⟨11696,by decide⟩) (atomRight ⟨11696,by decide⟩) := by
  have hs : atomSpan ⟨11696,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11696,by decide⟩ = (⟨3965086387,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11696,by decide⟩ = (⟨18357127,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11696_0_0j0
  · exact n11696_0_0j1
  · exact n11696_0_0j2
  · exact n11696_0_0j3
  · exact n11696_0_0j4
  · exact n11696_0_0j5
  · exact n11696_0_0j6
  · exact n11696_0_0j7
  · exact n11696_0_0j8
  · exact n11696_0_0j9
  · exact n11696_0_0j10
private theorem n11697_0_0j0 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t0
private theorem n11697_0_0j1 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t1
private theorem n11697_0_0j2 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t2
private theorem n11697_0_0j3 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t3
private theorem n11697_0_0j5 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t5
private theorem n11697_0_0j6 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11697_0_0v (fun _ => activeSpan140) n11697_0_0t6
private theorem n11697_0_0j7 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t7
private theorem n11697_0_0j8 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t8
private theorem n11697_0_0j9 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11697_0_0v (by simp) n11697_0_0t9
private theorem n11697_0_0j4 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11697_valid endpointValue11698_valid endpointPass11697_4
private theorem n11697_0_0j10 : SpanFeatureComponent (atomOwner ⟨11697,by decide⟩) 140 (⟨18357127,26214400,by decide,by decide⟩ : ℚ) (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11697_valid endpointValue11698_valid endpointPass11697_10
theorem atomReplay11697 : Numerics.SpanFeatureBounds (atomOwner ⟨11697,by decide⟩) (atomSpan ⟨11697,by decide⟩) (atomLeft ⟨11697,by decide⟩) (atomRight ⟨11697,by decide⟩) := by
  have hs : atomSpan ⟨11697,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11697,by decide⟩ = (⟨18357127,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11697,by decide⟩ = (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11697_0_0j0
  · exact n11697_0_0j1
  · exact n11697_0_0j2
  · exact n11697_0_0j3
  · exact n11697_0_0j4
  · exact n11697_0_0j5
  · exact n11697_0_0j6
  · exact n11697_0_0j7
  · exact n11697_0_0j8
  · exact n11697_0_0j9
  · exact n11697_0_0j10
private theorem n11698_0_0j0 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t0
private theorem n11698_0_0j1 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t1
private theorem n11698_0_0j2 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t2
private theorem n11698_0_0j3 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t3
private theorem n11698_0_0j5 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t5
private theorem n11698_0_0j6 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11698_0_0v (fun _ => activeSpan140) n11698_0_0t6
private theorem n11698_0_0j7 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t7
private theorem n11698_0_0j8 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t8
private theorem n11698_0_0j9 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11698_0_0v (by simp) n11698_0_0t9
private theorem n11698_0_0j4 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11698_valid endpointValue11699_valid endpointPass11698_4
private theorem n11698_0_0j10 : SpanFeatureComponent (atomOwner ⟨11698,by decide⟩) 140 (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) (⟨309785,442368,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11698_valid endpointValue11699_valid endpointPass11698_10
theorem atomReplay11698 : Numerics.SpanFeatureBounds (atomOwner ⟨11698,by decide⟩) (atomSpan ⟨11698,by decide⟩) (atomLeft ⟨11698,by decide⟩) (atomRight ⟨11698,by decide⟩) := by
  have hs : atomSpan ⟨11698,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11698,by decide⟩ = (⟨793038661,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11698,by decide⟩ = (⟨309785,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11698_0_0j0
  · exact n11698_0_0j1
  · exact n11698_0_0j2
  · exact n11698_0_0j3
  · exact n11698_0_0j4
  · exact n11698_0_0j5
  · exact n11698_0_0j6
  · exact n11698_0_0j7
  · exact n11698_0_0j8
  · exact n11698_0_0j9
  · exact n11698_0_0j10
private theorem n11699_0_0j0 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t0
private theorem n11699_0_0j1 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t1
private theorem n11699_0_0j2 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t2
private theorem n11699_0_0j3 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t3
private theorem n11699_0_0j5 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t5
private theorem n11699_0_0j6 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11699_0_0v (fun _ => activeSpan140) n11699_0_0t6
private theorem n11699_0_0j7 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t7
private theorem n11699_0_0j8 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t8
private theorem n11699_0_0j9 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11699_0_0v (by simp) n11699_0_0t9
private theorem n11699_0_0j4 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11699_valid endpointValue11700_valid endpointPass11699_4
private theorem n11699_0_0j10 : SpanFeatureComponent (atomOwner ⟨11699,by decide⟩) 140 (⟨309785,442368,by decide,by decide⟩ : ℚ) (⟨146863093,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11699_valid endpointValue11700_valid endpointPass11699_10
theorem atomReplay11699 : Numerics.SpanFeatureBounds (atomOwner ⟨11699,by decide⟩) (atomSpan ⟨11699,by decide⟩) (atomLeft ⟨11699,by decide⟩) (atomRight ⟨11699,by decide⟩) := by
  have hs : atomSpan ⟨11699,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11699,by decide⟩ = (⟨309785,442368,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11699,by decide⟩ = (⟨146863093,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11699_0_0j0
  · exact n11699_0_0j1
  · exact n11699_0_0j2
  · exact n11699_0_0j3
  · exact n11699_0_0j4
  · exact n11699_0_0j5
  · exact n11699_0_0j6
  · exact n11699_0_0j7
  · exact n11699_0_0j8
  · exact n11699_0_0j9
  · exact n11699_0_0j10
private theorem n11700_0_0j0 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t0
private theorem n11700_0_0j1 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t1
private theorem n11700_0_0j2 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t2
private theorem n11700_0_0j3 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t3
private theorem n11700_0_0j5 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t5
private theorem n11700_0_0j6 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11700_0_0v (fun _ => activeSpan140) n11700_0_0t6
private theorem n11700_0_0j7 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t7
private theorem n11700_0_0j8 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t8
private theorem n11700_0_0j9 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11700_0_0v (by simp) n11700_0_0t9
private theorem n11700_0_0j4 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11700_valid endpointValue11701_valid endpointPass11700_4
private theorem n11700_0_0j10 : SpanFeatureComponent (atomOwner ⟨11700,by decide⟩) 140 (⟨146863093,209715200,by decide,by decide⟩ : ℚ) (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11700_valid endpointValue11701_valid endpointPass11700_10
theorem atomReplay11700 : Numerics.SpanFeatureBounds (atomOwner ⟨11700,by decide⟩) (atomSpan ⟨11700,by decide⟩) (atomLeft ⟨11700,by decide⟩) (atomRight ⟨11700,by decide⟩) := by
  have hs : atomSpan ⟨11700,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11700,by decide⟩ = (⟨146863093,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11700,by decide⟩ = (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11700_0_0j0
  · exact n11700_0_0j1
  · exact n11700_0_0j2
  · exact n11700_0_0j3
  · exact n11700_0_0j4
  · exact n11700_0_0j5
  · exact n11700_0_0j6
  · exact n11700_0_0j7
  · exact n11700_0_0j8
  · exact n11700_0_0j9
  · exact n11700_0_0j10
private theorem n11701_0_0j0 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t0
private theorem n11701_0_0j1 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t1
private theorem n11701_0_0j2 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t2
private theorem n11701_0_0j3 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t3
private theorem n11701_0_0j5 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t5
private theorem n11701_0_0j6 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11701_0_0v (fun _ => activeSpan140) n11701_0_0t6
private theorem n11701_0_0j7 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t7
private theorem n11701_0_0j8 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t8
private theorem n11701_0_0j9 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11701_0_0v (by simp) n11701_0_0t9
private theorem n11701_0_0j4 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11701_valid endpointValue11702_valid endpointPass11701_4
private theorem n11701_0_0j10 : SpanFeatureComponent (atomOwner ⟨11701,by decide⟩) 140 (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) (⟨495669979,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11701_valid endpointValue11702_valid endpointPass11701_10
theorem atomReplay11701 : Numerics.SpanFeatureBounds (atomOwner ⟨11701,by decide⟩) (atomSpan ⟨11701,by decide⟩) (atomLeft ⟨11701,by decide⟩) (atomRight ⟨11701,by decide⟩) := by
  have hs : atomSpan ⟨11701,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11701,by decide⟩ = (⟨6344530513,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11701,by decide⟩ = (⟨495669979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11701_0_0j0
  · exact n11701_0_0j1
  · exact n11701_0_0j2
  · exact n11701_0_0j3
  · exact n11701_0_0j4
  · exact n11701_0_0j5
  · exact n11701_0_0j6
  · exact n11701_0_0j7
  · exact n11701_0_0j8
  · exact n11701_0_0j9
  · exact n11701_0_0j10
private theorem n11702_0_0j0 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t0
private theorem n11702_0_0j1 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t1
private theorem n11702_0_0j2 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t2
private theorem n11702_0_0j3 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t3
private theorem n11702_0_0j5 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t5
private theorem n11702_0_0j6 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11702_0_0v (fun _ => activeSpan140) n11702_0_0t6
private theorem n11702_0_0j7 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t7
private theorem n11702_0_0j8 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t8
private theorem n11702_0_0j9 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11702_0_0v (by simp) n11702_0_0t9
private theorem n11702_0_0j4 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11702_valid endpointValue11703_valid endpointPass11702_4
private theorem n11702_0_0j10 : SpanFeatureComponent (atomOwner ⟨11702,by decide⟩) 140 (⟨495669979,707788800,by decide,by decide⟩ : ℚ) (⟨234985973,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11702_valid endpointValue11703_valid endpointPass11702_10
theorem atomReplay11702 : Numerics.SpanFeatureBounds (atomOwner ⟨11702,by decide⟩) (atomSpan ⟨11702,by decide⟩) (atomLeft ⟨11702,by decide⟩) (atomRight ⟨11702,by decide⟩) := by
  have hs : atomSpan ⟨11702,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11702,by decide⟩ = (⟨495669979,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11702,by decide⟩ = (⟨234985973,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11702_0_0j0
  · exact n11702_0_0j1
  · exact n11702_0_0j2
  · exact n11702_0_0j3
  · exact n11702_0_0j4
  · exact n11702_0_0j5
  · exact n11702_0_0j6
  · exact n11702_0_0j7
  · exact n11702_0_0j8
  · exact n11702_0_0j9
  · exact n11702_0_0j10
private theorem n11703_0_0j0 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t0
private theorem n11703_0_0j1 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t1
private theorem n11703_0_0j2 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t2
private theorem n11703_0_0j3 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t3
private theorem n11703_0_0j5 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t5
private theorem n11703_0_0j6 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11703_0_0v (fun _ => activeSpan140) n11703_0_0t6
private theorem n11703_0_0j7 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t7
private theorem n11703_0_0j8 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t8
private theorem n11703_0_0j9 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11703_0_0v (by simp) n11703_0_0t9
private theorem n11703_0_0j4 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11703_valid endpointValue11704_valid endpointPass11703_4
private theorem n11703_0_0j10 : SpanFeatureComponent (atomOwner ⟨11703,by decide⟩) 140 (⟨234985973,335544320,by decide,by decide⟩ : ℚ) (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11703_valid endpointValue11704_valid endpointPass11703_10
theorem atomReplay11703 : Numerics.SpanFeatureBounds (atomOwner ⟨11703,by decide⟩) (atomSpan ⟨11703,by decide⟩) (atomLeft ⟨11703,by decide⟩) (atomRight ⟨11703,by decide⟩) := by
  have hs : atomSpan ⟨11703,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11703,by decide⟩ = (⟨234985973,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11703,by decide⟩ = (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11703_0_0j0
  · exact n11703_0_0j1
  · exact n11703_0_0j2
  · exact n11703_0_0j3
  · exact n11703_0_0j4
  · exact n11703_0_0j5
  · exact n11703_0_0j6
  · exact n11703_0_0j7
  · exact n11703_0_0j8
  · exact n11703_0_0j9
  · exact n11703_0_0j10
private theorem n11704_0_0j0 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t0
private theorem n11704_0_0j1 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t1
private theorem n11704_0_0j2 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t2
private theorem n11704_0_0j3 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t3
private theorem n11704_0_0j5 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t5
private theorem n11704_0_0j6 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11704_0_0v (fun _ => activeSpan140) n11704_0_0t6
private theorem n11704_0_0j7 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t7
private theorem n11704_0_0j8 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t8
private theorem n11704_0_0j9 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11704_0_0v (by simp) n11704_0_0t9
private theorem n11704_0_0j4 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11704_valid endpointValue11705_valid endpointPass11704_4
private theorem n11704_0_0j10 : SpanFeatureComponent (atomOwner ⟨11704,by decide⟩) 140 (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11704_valid endpointValue11705_valid endpointPass11704_10
theorem atomReplay11704 : Numerics.SpanFeatureBounds (atomOwner ⟨11704,by decide⟩) (atomSpan ⟨11704,by decide⟩) (atomLeft ⟨11704,by decide⟩) (atomRight ⟨11704,by decide⟩) := by
  have hs : atomSpan ⟨11704,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11704,by decide⟩ = (⟨3965416957,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11704,by decide⟩ = (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11704_0_0j0
  · exact n11704_0_0j1
  · exact n11704_0_0j2
  · exact n11704_0_0j3
  · exact n11704_0_0j4
  · exact n11704_0_0j5
  · exact n11704_0_0j6
  · exact n11704_0_0j7
  · exact n11704_0_0j8
  · exact n11704_0_0j9
  · exact n11704_0_0j10
private theorem n11705_0_0j0 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t0
private theorem n11705_0_0j1 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t1
private theorem n11705_0_0j2 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t2
private theorem n11705_0_0j3 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t3
private theorem n11705_0_0j5 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t5
private theorem n11705_0_0j6 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11705_0_0v (fun _ => activeSpan140) n11705_0_0t6
private theorem n11705_0_0j7 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t7
private theorem n11705_0_0j8 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t8
private theorem n11705_0_0j9 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11705_0_0v (by simp) n11705_0_0t9
private theorem n11705_0_0j4 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11705_valid endpointValue11706_valid endpointPass11705_4
private theorem n11705_0_0j10 : SpanFeatureComponent (atomOwner ⟨11705,by decide⟩) 140 (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) (⟨458967,655360,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11705_valid endpointValue11706_valid endpointPass11705_10
theorem atomReplay11705 : Numerics.SpanFeatureBounds (atomOwner ⟨11705,by decide⟩) (atomSpan ⟨11705,by decide⟩) (atomLeft ⟨11705,by decide⟩) (atomRight ⟨11705,by decide⟩) := by
  have hs : atomSpan ⟨11705,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11705,by decide⟩ = (⟨31723566553,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11705,by decide⟩ = (⟨458967,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11705_0_0j0
  · exact n11705_0_0j1
  · exact n11705_0_0j2
  · exact n11705_0_0j3
  · exact n11705_0_0j4
  · exact n11705_0_0j5
  · exact n11705_0_0j6
  · exact n11705_0_0j7
  · exact n11705_0_0j8
  · exact n11705_0_0j9
  · exact n11705_0_0j10
private theorem n11706_0_0j0 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t0
private theorem n11706_0_0j1 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t1
private theorem n11706_0_0j2 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t2
private theorem n11706_0_0j3 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t3
private theorem n11706_0_0j5 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t5
private theorem n11706_0_0j6 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11706_0_0v (fun _ => activeSpan140) n11706_0_0t6
private theorem n11706_0_0j7 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t7
private theorem n11706_0_0j8 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t8
private theorem n11706_0_0j9 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11706_0_0v (by simp) n11706_0_0t9
private theorem n11706_0_0j4 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11706_valid endpointValue11707_valid endpointPass11706_4
private theorem n11706_0_0j10 : SpanFeatureComponent (atomOwner ⟨11706,by decide⟩) 140 (⟨458967,655360,by decide,by decide⟩ : ℚ) (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11706_valid endpointValue11707_valid endpointPass11706_10
theorem atomReplay11706 : Numerics.SpanFeatureBounds (atomOwner ⟨11706,by decide⟩) (atomSpan ⟨11706,by decide⟩) (atomLeft ⟨11706,by decide⟩) (atomRight ⟨11706,by decide⟩) := by
  have hs : atomSpan ⟨11706,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11706,by decide⟩ = (⟨458967,655360,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11706,by decide⟩ = (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11706_0_0j0
  · exact n11706_0_0j1
  · exact n11706_0_0j2
  · exact n11706_0_0j3
  · exact n11706_0_0j4
  · exact n11706_0_0j5
  · exact n11706_0_0j6
  · exact n11706_0_0j7
  · exact n11706_0_0j8
  · exact n11706_0_0j9
  · exact n11706_0_0j10
private theorem n11707_0_0j0 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t0
private theorem n11707_0_0j1 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t1
private theorem n11707_0_0j2 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t2
private theorem n11707_0_0j3 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t3
private theorem n11707_0_0j5 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t5
private theorem n11707_0_0j6 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11707_0_0v (fun _ => activeSpan140) n11707_0_0t6
private theorem n11707_0_0j7 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t7
private theorem n11707_0_0j8 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t8
private theorem n11707_0_0j9 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11707_0_0v (by simp) n11707_0_0t9
private theorem n11707_0_0j4 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11707_valid endpointValue11708_valid endpointPass11707_4
private theorem n11707_0_0j10 : SpanFeatureComponent (atomOwner ⟨11707,by decide⟩) 140 (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11707_valid endpointValue11708_valid endpointPass11707_10
theorem atomReplay11707 : Numerics.SpanFeatureBounds (atomOwner ⟨11707,by decide⟩) (atomSpan ⟨11707,by decide⟩) (atomLeft ⟨11707,by decide⟩) (atomRight ⟨11707,by decide⟩) := by
  have hs : atomSpan ⟨11707,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11707,by decide⟩ = (⟨31724033111,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11707,by decide⟩ = (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11707_0_0j0
  · exact n11707_0_0j1
  · exact n11707_0_0j2
  · exact n11707_0_0j3
  · exact n11707_0_0j4
  · exact n11707_0_0j5
  · exact n11707_0_0j6
  · exact n11707_0_0j7
  · exact n11707_0_0j8
  · exact n11707_0_0j9
  · exact n11707_0_0j10
private theorem n11708_0_0j0 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t0
private theorem n11708_0_0j1 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t1
private theorem n11708_0_0j2 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t2
private theorem n11708_0_0j3 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t3
private theorem n11708_0_0j5 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t5
private theorem n11708_0_0j6 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11708_0_0v (fun _ => activeSpan140) n11708_0_0t6
private theorem n11708_0_0j7 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t7
private theorem n11708_0_0j8 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t8
private theorem n11708_0_0j9 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11708_0_0v (by simp) n11708_0_0t9
private theorem n11708_0_0j4 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11708_valid endpointValue11709_valid endpointPass11708_4
private theorem n11708_0_0j10 : SpanFeatureComponent (atomOwner ⟨11708,by decide⟩) 140 (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11708_valid endpointValue11709_valid endpointPass11708_10
theorem atomReplay11708 : Numerics.SpanFeatureBounds (atomOwner ⟨11708,by decide⟩) (atomSpan ⟨11708,by decide⟩) (atomLeft ⟨11708,by decide⟩) (atomRight ⟨11708,by decide⟩) := by
  have hs : atomSpan ⟨11708,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11708,by decide⟩ = (⟨793106719,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11708,by decide⟩ = (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11708_0_0j0
  · exact n11708_0_0j1
  · exact n11708_0_0j2
  · exact n11708_0_0j3
  · exact n11708_0_0j4
  · exact n11708_0_0j5
  · exact n11708_0_0j6
  · exact n11708_0_0j7
  · exact n11708_0_0j8
  · exact n11708_0_0j9
  · exact n11708_0_0j10
private theorem n11709_0_0j0 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t0
private theorem n11709_0_0j1 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t1
private theorem n11709_0_0j2 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t2
private theorem n11709_0_0j3 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t3
private theorem n11709_0_0j5 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t5
private theorem n11709_0_0j6 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11709_0_0v (fun _ => activeSpan140) n11709_0_0t6
private theorem n11709_0_0j7 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t7
private theorem n11709_0_0j8 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t8
private theorem n11709_0_0j9 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11709_0_0v (by simp) n11709_0_0t9
private theorem n11709_0_0j4 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11709_valid endpointValue11710_valid endpointPass11709_4
private theorem n11709_0_0j10 : SpanFeatureComponent (atomOwner ⟨11709,by decide⟩) 140 (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) (⟨495699137,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11709_valid endpointValue11710_valid endpointPass11709_10
theorem atomReplay11709 : Numerics.SpanFeatureBounds (atomOwner ⟨11709,by decide⟩) (atomSpan ⟨11709,by decide⟩) (atomLeft ⟨11709,by decide⟩) (atomRight ⟨11709,by decide⟩) := by
  have hs : atomSpan ⟨11709,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11709,by decide⟩ = (⟨1174981703,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11709,by decide⟩ = (⟨495699137,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11709_0_0j0
  · exact n11709_0_0j1
  · exact n11709_0_0j2
  · exact n11709_0_0j3
  · exact n11709_0_0j4
  · exact n11709_0_0j5
  · exact n11709_0_0j6
  · exact n11709_0_0j7
  · exact n11709_0_0j8
  · exact n11709_0_0j9
  · exact n11709_0_0j10
private theorem n11710_0_0j0 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t0
private theorem n11710_0_0j1 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t1
private theorem n11710_0_0j2 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t2
private theorem n11710_0_0j3 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t3
private theorem n11710_0_0j5 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t5
private theorem n11710_0_0j6 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11710_0_0v (fun _ => activeSpan140) n11710_0_0t6
private theorem n11710_0_0j7 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t7
private theorem n11710_0_0j8 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t8
private theorem n11710_0_0j9 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11710_0_0v (by simp) n11710_0_0t9
private theorem n11710_0_0j4 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11710_valid endpointValue11711_valid endpointPass11710_4
private theorem n11710_0_0j10 : SpanFeatureComponent (atomOwner ⟨11710,by decide⟩) 140 (⟨495699137,707788800,by decide,by decide⟩ : ℚ) (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11710_valid endpointValue11711_valid endpointPass11710_10
theorem atomReplay11710 : Numerics.SpanFeatureBounds (atomOwner ⟨11710,by decide⟩) (atomSpan ⟨11710,by decide⟩) (atomLeft ⟨11710,by decide⟩) (atomRight ⟨11710,by decide⟩) := by
  have hs : atomSpan ⟨11710,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11710,by decide⟩ = (⟨495699137,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11710,by decide⟩ = (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11710_0_0j0
  · exact n11710_0_0j1
  · exact n11710_0_0j2
  · exact n11710_0_0j3
  · exact n11710_0_0j4
  · exact n11710_0_0j5
  · exact n11710_0_0j6
  · exact n11710_0_0j7
  · exact n11710_0_0j8
  · exact n11710_0_0j9
  · exact n11710_0_0j10
private theorem n11711_0_0j0 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t0
private theorem n11711_0_0j1 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t1
private theorem n11711_0_0j2 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t2
private theorem n11711_0_0j3 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t3
private theorem n11711_0_0j5 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t5
private theorem n11711_0_0j6 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes140) n11711_0_0v (fun _ => activeSpan140) n11711_0_0t6
private theorem n11711_0_0j7 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t7
private theorem n11711_0_0j8 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t8
private theorem n11711_0_0j9 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n11711_0_0v (by simp) n11711_0_0t9
private theorem n11711_0_0j4 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion155.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue11711_valid endpointValue11712_valid endpointPass11711_4
private theorem n11711_0_0j10 : SpanFeatureComponent (atomOwner ⟨11711,by decide⟩) 140 (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) (⟨146876051,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_baseline_amplitude_region_component (by decide +kernel) (by decide +kernel) (by decide) (by unfold arcSpan; decide) (derivativeRegion308.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_baseline_check endpointValue11711_valid endpointValue11712_valid endpointPass11711_10
theorem atomReplay11711 : Numerics.SpanFeatureBounds (atomOwner ⟨11711,by decide⟩) (atomSpan ⟨11711,by decide⟩) (atomLeft ⟨11711,by decide⟩) (atomRight ⟨11711,by decide⟩) := by
  have hs : atomSpan ⟨11711,by decide⟩ = 140 := by decide +kernel
  have hl : atomLeft ⟨11711,by decide⟩ = (⟨6344997023,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨11711,by decide⟩ = (⟨146876051,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n11711_0_0j0
  · exact n11711_0_0j1
  · exact n11711_0_0j2
  · exact n11711_0_0j3
  · exact n11711_0_0j4
  · exact n11711_0_0j5
  · exact n11711_0_0j6
  · exact n11711_0_0j7
  · exact n11711_0_0j8
  · exact n11711_0_0j9
  · exact n11711_0_0j10

theorem replayPart365 : CoversIndices AtomReplayed 11680 11712 := by
  refine coversIndices_of_fin (P := AtomReplayed) 11680 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay11680
  · intro h
    exact atomReplay11681
  · intro h
    exact atomReplay11682
  · intro h
    exact atomReplay11683
  · intro h
    exact atomReplay11684
  · intro h
    exact atomReplay11685
  · intro h
    exact atomReplay11686
  · intro h
    exact atomReplay11687
  · intro h
    exact atomReplay11688
  · intro h
    exact atomReplay11689
  · intro h
    exact atomReplay11690
  · intro h
    exact atomReplay11691
  · intro h
    exact atomReplay11692
  · intro h
    exact atomReplay11693
  · intro h
    exact atomReplay11694
  · intro h
    exact atomReplay11695
  · intro h
    exact atomReplay11696
  · intro h
    exact atomReplay11697
  · intro h
    exact atomReplay11698
  · intro h
    exact atomReplay11699
  · intro h
    exact atomReplay11700
  · intro h
    exact atomReplay11701
  · intro h
    exact atomReplay11702
  · intro h
    exact atomReplay11703
  · intro h
    exact atomReplay11704
  · intro h
    exact atomReplay11705
  · intro h
    exact atomReplay11706
  · intro h
    exact atomReplay11707
  · intro h
    exact atomReplay11708
  · intro h
    exact atomReplay11709
  · intro h
    exact atomReplay11710
  · intro h
    exact atomReplay11711
end Frankl.CertificateFeature
