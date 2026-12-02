import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part279
import Frankl.CertificateFeatureReplay.Part277
import Frankl.CertificateActiveSets.Part033
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n8928_0_0j0 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t0
private theorem n8928_0_0j1 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t1
private theorem n8928_0_0j2 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t2
private theorem n8928_0_0j3 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t3
private theorem n8928_0_0j5 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t5
private theorem n8928_0_0j6 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8928_0_0v (fun _ => activeSpan134) n8928_0_0t6
private theorem n8928_0_0j7 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t7
private theorem n8928_0_0j8 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t8
private theorem n8928_0_0j9 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8928_0_0v (by simp) n8928_0_0t9
private theorem n8928_0_0j4 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8928_valid endpointValue8929_valid endpointPass8928_4
private theorem n8928_0_0j10 : SpanFeatureComponent (atomOwner ⟨8928,by decide⟩) 134 (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) (⟨17638373,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8928_valid endpointValue8929_valid endpointPass8928_10
theorem atomReplay8928 : Numerics.SpanFeatureBounds (atomOwner ⟨8928,by decide⟩) (atomSpan ⟨8928,by decide⟩) (atomLeft ⟨8928,by decide⟩) (atomRight ⟨8928,by decide⟩) := by
  have hs : atomSpan ⟨8928,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8928,by decide⟩ = (⟨30478669957,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8928,by decide⟩ = (⟨17638373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8928_0_0j0
  · exact n8928_0_0j1
  · exact n8928_0_0j2
  · exact n8928_0_0j3
  · exact n8928_0_0j4
  · exact n8928_0_0j5
  · exact n8928_0_0j6
  · exact n8928_0_0j7
  · exact n8928_0_0j8
  · exact n8928_0_0j9
  · exact n8928_0_0j10
private theorem n8929_0_0j0 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t0
private theorem n8929_0_0j1 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t1
private theorem n8929_0_0j2 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t2
private theorem n8929_0_0j3 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t3
private theorem n8929_0_0j5 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t5
private theorem n8929_0_0j6 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8929_0_0v (fun _ => activeSpan134) n8929_0_0t6
private theorem n8929_0_0j7 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t7
private theorem n8929_0_0j8 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t8
private theorem n8929_0_0j9 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8929_0_0v (by simp) n8929_0_0t9
private theorem n8929_0_0j4 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8929_valid endpointValue8930_valid endpointPass8929_4
private theorem n8929_0_0j10 : SpanFeatureComponent (atomOwner ⟨8929,by decide⟩) 134 (⟨17638373,26214400,by decide,by decide⟩ : ℚ) (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8929_valid endpointValue8930_valid endpointPass8929_10
theorem atomReplay8929 : Numerics.SpanFeatureBounds (atomOwner ⟨8929,by decide⟩) (atomSpan ⟨8929,by decide⟩) (atomLeft ⟨8929,by decide⟩) (atomRight ⟨8929,by decide⟩) := by
  have hs : atomSpan ⟨8929,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8929,by decide⟩ = (⟨17638373,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8929,by decide⟩ = (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8929_0_0j0
  · exact n8929_0_0j1
  · exact n8929_0_0j2
  · exact n8929_0_0j3
  · exact n8929_0_0j4
  · exact n8929_0_0j5
  · exact n8929_0_0j6
  · exact n8929_0_0j7
  · exact n8929_0_0j8
  · exact n8929_0_0j9
  · exact n8929_0_0j10
private theorem n8930_0_0j0 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t0
private theorem n8930_0_0j1 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t1
private theorem n8930_0_0j2 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t2
private theorem n8930_0_0j3 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t3
private theorem n8930_0_0j5 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t5
private theorem n8930_0_0j6 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8930_0_0v (fun _ => activeSpan134) n8930_0_0t6
private theorem n8930_0_0j7 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t7
private theorem n8930_0_0j8 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t8
private theorem n8930_0_0j9 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8930_0_0v (by simp) n8930_0_0t9
private theorem n8930_0_0j4 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8930_valid endpointValue8931_valid endpointPass8930_4
private theorem n8930_0_0j10 : SpanFeatureComponent (atomOwner ⟨8930,by decide⟩) 134 (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8930_valid endpointValue8931_valid endpointPass8930_10
theorem atomReplay8930 : Numerics.SpanFeatureBounds (atomOwner ⟨8930,by decide⟩) (atomSpan ⟨8930,by decide⟩) (atomLeft ⟨8930,by decide⟩) (atomRight ⟨8930,by decide⟩) := by
  have hs : atomSpan ⟨8930,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8930,by decide⟩ = (⟨6095909383,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8930,by decide⟩ = (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8930_0_0j0
  · exact n8930_0_0j1
  · exact n8930_0_0j2
  · exact n8930_0_0j3
  · exact n8930_0_0j4
  · exact n8930_0_0j5
  · exact n8930_0_0j6
  · exact n8930_0_0j7
  · exact n8930_0_0j8
  · exact n8930_0_0j9
  · exact n8930_0_0j10
private theorem n8931_0_0j0 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t0
private theorem n8931_0_0j1 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t1
private theorem n8931_0_0j2 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t2
private theorem n8931_0_0j3 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t3
private theorem n8931_0_0j5 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t5
private theorem n8931_0_0j6 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8931_0_0v (fun _ => activeSpan134) n8931_0_0t6
private theorem n8931_0_0j7 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t7
private theorem n8931_0_0j8 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t8
private theorem n8931_0_0j9 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8931_0_0v (by simp) n8931_0_0t9
private theorem n8931_0_0j4 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8931_valid endpointValue8932_valid endpointPass8931_4
private theorem n8931_0_0j10 : SpanFeatureComponent (atomOwner ⟨8931,by decide⟩) 134 (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) (⟨225780911,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8931_valid endpointValue8932_valid endpointPass8931_10
theorem atomReplay8931 : Numerics.SpanFeatureBounds (atomOwner ⟨8931,by decide⟩) (atomSpan ⟨8931,by decide⟩) (atomLeft ⟨8931,by decide⟩) (atomRight ⟨8931,by decide⟩) := by
  have hs : atomSpan ⟨8931,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8931,by decide⟩ = (⟨3809998133,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8931,by decide⟩ = (⟨225780911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8931_0_0j0
  · exact n8931_0_0j1
  · exact n8931_0_0j2
  · exact n8931_0_0j3
  · exact n8931_0_0j4
  · exact n8931_0_0j5
  · exact n8931_0_0j6
  · exact n8931_0_0j7
  · exact n8931_0_0j8
  · exact n8931_0_0j9
  · exact n8931_0_0j10
private theorem n8932_0_0j0 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t0
private theorem n8932_0_0j1 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t1
private theorem n8932_0_0j2 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t2
private theorem n8932_0_0j3 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t3
private theorem n8932_0_0j5 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t5
private theorem n8932_0_0j6 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8932_0_0v (fun _ => activeSpan134) n8932_0_0t6
private theorem n8932_0_0j7 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t7
private theorem n8932_0_0j8 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t8
private theorem n8932_0_0j9 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8932_0_0v (by simp) n8932_0_0t9
private theorem n8932_0_0j4 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8932_valid endpointValue8933_valid endpointPass8932_4
private theorem n8932_0_0j10 : SpanFeatureComponent (atomOwner ⟨8932,by decide⟩) 134 (⟨225780911,335544320,by decide,by decide⟩ : ℚ) (⟨59532931,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8932_valid endpointValue8933_valid endpointPass8932_10
theorem atomReplay8932 : Numerics.SpanFeatureBounds (atomOwner ⟨8932,by decide⟩) (atomSpan ⟨8932,by decide⟩) (atomLeft ⟨8932,by decide⟩) (atomRight ⟨8932,by decide⟩) := by
  have hs : atomSpan ⟨8932,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8932,by decide⟩ = (⟨225780911,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8932,by decide⟩ = (⟨59532931,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8932_0_0j0
  · exact n8932_0_0j1
  · exact n8932_0_0j2
  · exact n8932_0_0j3
  · exact n8932_0_0j4
  · exact n8932_0_0j5
  · exact n8932_0_0j6
  · exact n8932_0_0j7
  · exact n8932_0_0j8
  · exact n8932_0_0j9
  · exact n8932_0_0j10
private theorem n8933_0_0j0 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t0
private theorem n8933_0_0j1 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t1
private theorem n8933_0_0j2 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t2
private theorem n8933_0_0j3 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t3
private theorem n8933_0_0j5 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t5
private theorem n8933_0_0j6 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8933_0_0v (fun _ => activeSpan134) n8933_0_0t6
private theorem n8933_0_0j7 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t7
private theorem n8933_0_0j8 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t8
private theorem n8933_0_0j9 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8933_0_0v (by simp) n8933_0_0t9
private theorem n8933_0_0j4 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8933_valid endpointValue8934_valid endpointPass8933_4
private theorem n8933_0_0j10 : SpanFeatureComponent (atomOwner ⟨8933,by decide⟩) 134 (⟨59532931,88473600,by decide,by decide⟩ : ℚ) (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8933_valid endpointValue8934_valid endpointPass8933_10
theorem atomReplay8933 : Numerics.SpanFeatureBounds (atomOwner ⟨8933,by decide⟩) (atomSpan ⟨8933,by decide⟩) (atomLeft ⟨8933,by decide⟩) (atomRight ⟨8933,by decide⟩) := by
  have hs : atomSpan ⟨8933,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8933,by decide⟩ = (⟨59532931,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8933,by decide⟩ = (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8933_0_0j0
  · exact n8933_0_0j1
  · exact n8933_0_0j2
  · exact n8933_0_0j3
  · exact n8933_0_0j4
  · exact n8933_0_0j5
  · exact n8933_0_0j6
  · exact n8933_0_0j7
  · exact n8933_0_0j8
  · exact n8933_0_0j9
  · exact n8933_0_0j10
private theorem n8934_0_0j0 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t0
private theorem n8934_0_0j1 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t1
private theorem n8934_0_0j2 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t2
private theorem n8934_0_0j3 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t3
private theorem n8934_0_0j5 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t5
private theorem n8934_0_0j6 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8934_0_0v (fun _ => activeSpan134) n8934_0_0t6
private theorem n8934_0_0j7 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t7
private theorem n8934_0_0j8 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t8
private theorem n8934_0_0j9 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8934_0_0v (by simp) n8934_0_0t9
private theorem n8934_0_0j4 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8934_valid endpointValue8935_valid endpointPass8934_4
private theorem n8934_0_0j10 : SpanFeatureComponent (atomOwner ⟨8934,by decide⟩) 134 (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) (⟨28223829,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8934_valid endpointValue8935_valid endpointPass8934_10
theorem atomReplay8934 : Numerics.SpanFeatureBounds (atomOwner ⟨8934,by decide⟩) (atomSpan ⟨8934,by decide⟩) (atomLeft ⟨8934,by decide⟩) (atomRight ⟨8934,by decide⟩) := by
  have hs : atomSpan ⟨8934,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8934,by decide⟩ = (⟨30481298119,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8934,by decide⟩ = (⟨28223829,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8934_0_0j0
  · exact n8934_0_0j1
  · exact n8934_0_0j2
  · exact n8934_0_0j3
  · exact n8934_0_0j4
  · exact n8934_0_0j5
  · exact n8934_0_0j6
  · exact n8934_0_0j7
  · exact n8934_0_0j8
  · exact n8934_0_0j9
  · exact n8934_0_0j10
private theorem n8935_0_0j0 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t0
private theorem n8935_0_0j1 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t1
private theorem n8935_0_0j2 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t2
private theorem n8935_0_0j3 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t3
private theorem n8935_0_0j5 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t5
private theorem n8935_0_0j6 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8935_0_0v (fun _ => activeSpan134) n8935_0_0t6
private theorem n8935_0_0j7 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t7
private theorem n8935_0_0j8 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t8
private theorem n8935_0_0j9 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8935_0_0v (by simp) n8935_0_0t9
private theorem n8935_0_0j4 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8935_valid endpointValue8936_valid endpointPass8935_4
private theorem n8935_0_0j10 : SpanFeatureComponent (atomOwner ⟨8935,by decide⟩) 134 (⟨28223829,41943040,by decide,by decide⟩ : ℚ) (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8935_valid endpointValue8936_valid endpointPass8935_10
theorem atomReplay8935 : Numerics.SpanFeatureBounds (atomOwner ⟨8935,by decide⟩) (atomSpan ⟨8935,by decide⟩) (atomLeft ⟨8935,by decide⟩) (atomRight ⟨8935,by decide⟩) := by
  have hs : atomSpan ⟨8935,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8935,by decide⟩ = (⟨28223829,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8935,by decide⟩ = (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8935_0_0j0
  · exact n8935_0_0j1
  · exact n8935_0_0j2
  · exact n8935_0_0j3
  · exact n8935_0_0j4
  · exact n8935_0_0j5
  · exact n8935_0_0j6
  · exact n8935_0_0j7
  · exact n8935_0_0j8
  · exact n8935_0_0j9
  · exact n8935_0_0j10
private theorem n8936_0_0j0 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t0
private theorem n8936_0_0j1 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t1
private theorem n8936_0_0j2 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t2
private theorem n8936_0_0j3 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t3
private theorem n8936_0_0j5 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t5
private theorem n8936_0_0j6 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8936_0_0v (fun _ => activeSpan134) n8936_0_0t6
private theorem n8936_0_0j7 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t7
private theorem n8936_0_0j8 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t8
private theorem n8936_0_0j9 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8936_0_0v (by simp) n8936_0_0t9
private theorem n8936_0_0j4 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8936_valid endpointValue8937_valid endpointPass8936_4
private theorem n8936_0_0j10 : SpanFeatureComponent (atomOwner ⟨8936,by decide⟩) 134 (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) (⟨95258153,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8936_valid endpointValue8937_valid endpointPass8936_10
theorem atomReplay8936 : Numerics.SpanFeatureBounds (atomOwner ⟨8936,by decide⟩) (atomSpan ⟨8936,by decide⟩) (atomLeft ⟨8936,by decide⟩) (atomRight ⟨8936,by decide⟩) := by
  have hs : atomSpan ⟨8936,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8936,by decide⟩ = (⟨30482172269,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8936,by decide⟩ = (⟨95258153,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8936_0_0j0
  · exact n8936_0_0j1
  · exact n8936_0_0j2
  · exact n8936_0_0j3
  · exact n8936_0_0j4
  · exact n8936_0_0j5
  · exact n8936_0_0j6
  · exact n8936_0_0j7
  · exact n8936_0_0j8
  · exact n8936_0_0j9
  · exact n8936_0_0j10
private theorem n8937_0_0j0 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t0
private theorem n8937_0_0j1 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t1
private theorem n8937_0_0j2 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t2
private theorem n8937_0_0j3 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t3
private theorem n8937_0_0j5 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t5
private theorem n8937_0_0j6 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8937_0_0v (fun _ => activeSpan134) n8937_0_0t6
private theorem n8937_0_0j7 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t7
private theorem n8937_0_0j8 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t8
private theorem n8937_0_0j9 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8937_0_0v (by simp) n8937_0_0t9
private theorem n8937_0_0j4 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8937_valid endpointValue8938_valid endpointPass8937_4
private theorem n8937_0_0j10 : SpanFeatureComponent (atomOwner ⟨8937,by decide⟩) 134 (⟨95258153,141557760,by decide,by decide⟩ : ℚ) (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8937_valid endpointValue8938_valid endpointPass8937_10
theorem atomReplay8937 : Numerics.SpanFeatureBounds (atomOwner ⟨8937,by decide⟩) (atomSpan ⟨8937,by decide⟩) (atomLeft ⟨8937,by decide⟩) (atomRight ⟨8937,by decide⟩) := by
  have hs : atomSpan ⟨8937,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8937,by decide⟩ = (⟨95258153,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8937,by decide⟩ = (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8937_0_0j0
  · exact n8937_0_0j1
  · exact n8937_0_0j2
  · exact n8937_0_0j3
  · exact n8937_0_0j4
  · exact n8937_0_0j5
  · exact n8937_0_0j6
  · exact n8937_0_0j7
  · exact n8937_0_0j8
  · exact n8937_0_0j9
  · exact n8937_0_0j10
private theorem n8938_0_0j0 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t0
private theorem n8938_0_0j1 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t1
private theorem n8938_0_0j2 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t2
private theorem n8938_0_0j3 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t3
private theorem n8938_0_0j5 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t5
private theorem n8938_0_0j6 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8938_0_0v (fun _ => activeSpan134) n8938_0_0t6
private theorem n8938_0_0j7 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t7
private theorem n8938_0_0j8 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t8
private theorem n8938_0_0j9 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8938_0_0v (by simp) n8938_0_0t9
private theorem n8938_0_0j4 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8938_valid endpointValue8939_valid endpointPass8938_4
private theorem n8938_0_0j10 : SpanFeatureComponent (atomOwner ⟨8938,by decide⟩) 134 (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8938_valid endpointValue8939_valid endpointPass8938_10
theorem atomReplay8938 : Numerics.SpanFeatureBounds (atomOwner ⟨8938,by decide⟩) (atomSpan ⟨8938,by decide⟩) (atomLeft ⟨8938,by decide⟩) (atomRight ⟨8938,by decide⟩) := by
  have hs : atomSpan ⟨8938,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8938,by decide⟩ = (⟨1129001681,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8938,by decide⟩ = (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8938_0_0j0
  · exact n8938_0_0j1
  · exact n8938_0_0j2
  · exact n8938_0_0j3
  · exact n8938_0_0j4
  · exact n8938_0_0j5
  · exact n8938_0_0j6
  · exact n8938_0_0j7
  · exact n8938_0_0j8
  · exact n8938_0_0j9
  · exact n8938_0_0j10
private theorem n8939_0_0j0 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t0
private theorem n8939_0_0j1 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t1
private theorem n8939_0_0j2 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t2
private theorem n8939_0_0j3 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t3
private theorem n8939_0_0j5 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t5
private theorem n8939_0_0j6 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8939_0_0v (fun _ => activeSpan134) n8939_0_0t6
private theorem n8939_0_0j7 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t7
private theorem n8939_0_0j8 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t8
private theorem n8939_0_0j9 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8939_0_0v (by simp) n8939_0_0t9
private theorem n8939_0_0j4 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8939_valid endpointValue8940_valid endpointPass8939_4
private theorem n8939_0_0j10 : SpanFeatureComponent (atomOwner ⟨8939,by decide⟩) 134 (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8939_valid endpointValue8940_valid endpointPass8939_10
theorem atomReplay8939 : Numerics.SpanFeatureBounds (atomOwner ⟨8939,by decide⟩) (atomSpan ⟨8939,by decide⟩) (atomLeft ⟨8939,by decide⟩) (atomRight ⟨8939,by decide⟩) := by
  have hs : atomSpan ⟨8939,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8939,by decide⟩ = (⟨3810435193,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8939,by decide⟩ = (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8939_0_0j0
  · exact n8939_0_0j1
  · exact n8939_0_0j2
  · exact n8939_0_0j3
  · exact n8939_0_0j4
  · exact n8939_0_0j5
  · exact n8939_0_0j6
  · exact n8939_0_0j7
  · exact n8939_0_0j8
  · exact n8939_0_0j9
  · exact n8939_0_0j10
private theorem n8940_0_0j0 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t0
private theorem n8940_0_0j1 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t1
private theorem n8940_0_0j2 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t2
private theorem n8940_0_0j3 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t3
private theorem n8940_0_0j5 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t5
private theorem n8940_0_0j6 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8940_0_0v (fun _ => activeSpan134) n8940_0_0t6
private theorem n8940_0_0j7 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t7
private theorem n8940_0_0j8 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t8
private theorem n8940_0_0j9 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8940_0_0v (by simp) n8940_0_0t9
private theorem n8940_0_0j4 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8940_valid endpointValue8941_valid endpointPass8940_4
private theorem n8940_0_0j10 : SpanFeatureComponent (atomOwner ⟨8940,by decide⟩) 134 (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) (⟨275647,409600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8940_valid endpointValue8941_valid endpointPass8940_10
theorem atomReplay8940 : Numerics.SpanFeatureBounds (atomOwner ⟨8940,by decide⟩) (atomSpan ⟨8940,by decide⟩) (atomLeft ⟨8940,by decide⟩) (atomRight ⟨8940,by decide⟩) := by
  have hs : atomSpan ⟨8940,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8940,by decide⟩ = (⟨1219356697,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8940,by decide⟩ = (⟨275647,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8940_0_0j0
  · exact n8940_0_0j1
  · exact n8940_0_0j2
  · exact n8940_0_0j3
  · exact n8940_0_0j4
  · exact n8940_0_0j5
  · exact n8940_0_0j6
  · exact n8940_0_0j7
  · exact n8940_0_0j8
  · exact n8940_0_0j9
  · exact n8940_0_0j10
private theorem n8941_0_0j0 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t0
private theorem n8941_0_0j1 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t1
private theorem n8941_0_0j2 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t2
private theorem n8941_0_0j3 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t3
private theorem n8941_0_0j5 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t5
private theorem n8941_0_0j6 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8941_0_0v (fun _ => activeSpan134) n8941_0_0t6
private theorem n8941_0_0j7 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t7
private theorem n8941_0_0j8 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t8
private theorem n8941_0_0j9 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8941_0_0v (by simp) n8941_0_0t9
private theorem n8941_0_0j4 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8941_valid endpointValue8942_valid endpointPass8941_4
private theorem n8941_0_0j10 : SpanFeatureComponent (atomOwner ⟨8941,by decide⟩) 134 (⟨275647,409600,by decide,by decide⟩ : ℚ) (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8941_valid endpointValue8942_valid endpointPass8941_10
theorem atomReplay8941 : Numerics.SpanFeatureBounds (atomOwner ⟨8941,by decide⟩) (atomSpan ⟨8941,by decide⟩) (atomLeft ⟨8941,by decide⟩) (atomRight ⟨8941,by decide⟩) := by
  have hs : atomSpan ⟨8941,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8941,by decide⟩ = (⟨275647,409600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8941,by decide⟩ = (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8941_0_0j0
  · exact n8941_0_0j1
  · exact n8941_0_0j2
  · exact n8941_0_0j3
  · exact n8941_0_0j4
  · exact n8941_0_0j5
  · exact n8941_0_0j6
  · exact n8941_0_0j7
  · exact n8941_0_0j8
  · exact n8941_0_0j9
  · exact n8941_0_0j10
private theorem n8942_0_0j0 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t0
private theorem n8942_0_0j1 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t1
private theorem n8942_0_0j2 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t2
private theorem n8942_0_0j3 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t3
private theorem n8942_0_0j5 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t5
private theorem n8942_0_0j6 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8942_0_0v (fun _ => activeSpan134) n8942_0_0t6
private theorem n8942_0_0j7 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t7
private theorem n8942_0_0j8 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t8
private theorem n8942_0_0j9 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8942_0_0v (by simp) n8942_0_0t9
private theorem n8942_0_0j4 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8942_valid endpointValue8943_valid endpointPass8942_4
private theorem n8942_0_0j10 : SpanFeatureComponent (atomOwner ⟨8942,by decide⟩) 134 (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8942_valid endpointValue8943_valid endpointPass8942_10
theorem atomReplay8942 : Numerics.SpanFeatureBounds (atomOwner ⟨8942,by decide⟩) (atomSpan ⟨8942,by decide⟩) (atomLeft ⟨8942,by decide⟩) (atomRight ⟨8942,by decide⟩) := by
  have hs : atomSpan ⟨8942,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8942,by decide⟩ = (⟨6096957667,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8942,by decide⟩ = (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8942_0_0j0
  · exact n8942_0_0j1
  · exact n8942_0_0j2
  · exact n8942_0_0j3
  · exact n8942_0_0j4
  · exact n8942_0_0j5
  · exact n8942_0_0j6
  · exact n8942_0_0j7
  · exact n8942_0_0j8
  · exact n8942_0_0j9
  · exact n8942_0_0j10
private theorem n8943_0_0j0 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t0
private theorem n8943_0_0j1 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t1
private theorem n8943_0_0j2 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t2
private theorem n8943_0_0j3 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t3
private theorem n8943_0_0j5 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t5
private theorem n8943_0_0j6 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8943_0_0v (fun _ => activeSpan134) n8943_0_0t6
private theorem n8943_0_0j7 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t7
private theorem n8943_0_0j8 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t8
private theorem n8943_0_0j9 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8943_0_0v (by simp) n8943_0_0t9
private theorem n8943_0_0j4 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8943_valid endpointValue8944_valid endpointPass8943_4
private theorem n8943_0_0j10 : SpanFeatureComponent (atomOwner ⟨8943,by decide⟩) 134 (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8943_valid endpointValue8944_valid endpointPass8943_10
theorem atomReplay8943 : Numerics.SpanFeatureBounds (atomOwner ⟨8943,by decide⟩) (atomSpan ⟨8943,by decide⟩) (atomLeft ⟨8943,by decide⟩) (atomRight ⟨8943,by decide⟩) := by
  have hs : atomSpan ⟨8943,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8943,by decide⟩ = (⟨3810652919,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8943,by decide⟩ = (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8943_0_0j0
  · exact n8943_0_0j1
  · exact n8943_0_0j2
  · exact n8943_0_0j3
  · exact n8943_0_0j4
  · exact n8943_0_0j5
  · exact n8943_0_0j6
  · exact n8943_0_0j7
  · exact n8943_0_0j8
  · exact n8943_0_0j9
  · exact n8943_0_0j10
private theorem n8944_0_0j0 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t0
private theorem n8944_0_0j1 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t1
private theorem n8944_0_0j2 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t2
private theorem n8944_0_0j3 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t3
private theorem n8944_0_0j5 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t5
private theorem n8944_0_0j6 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8944_0_0v (fun _ => activeSpan134) n8944_0_0t6
private theorem n8944_0_0j7 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t7
private theorem n8944_0_0j8 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t8
private theorem n8944_0_0j9 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8944_0_0v (by simp) n8944_0_0t9
private theorem n8944_0_0j4 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8944_valid endpointValue8945_valid endpointPass8944_4
private theorem n8944_0_0j10 : SpanFeatureComponent (atomOwner ⟨8944,by decide⟩) 134 (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) (⟨95269039,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8944_valid endpointValue8945_valid endpointPass8944_10
theorem atomReplay8944 : Numerics.SpanFeatureBounds (atomOwner ⟨8944,by decide⟩) (atomSpan ⟨8944,by decide⟩) (atomLeft ⟨8944,by decide⟩) (atomRight ⟨8944,by decide⟩) := by
  have hs : atomSpan ⟨8944,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8944,by decide⟩ = (⟨1129098447,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8944,by decide⟩ = (⟨95269039,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8944_0_0j0
  · exact n8944_0_0j1
  · exact n8944_0_0j2
  · exact n8944_0_0j3
  · exact n8944_0_0j4
  · exact n8944_0_0j5
  · exact n8944_0_0j6
  · exact n8944_0_0j7
  · exact n8944_0_0j8
  · exact n8944_0_0j9
  · exact n8944_0_0j10
private theorem n8945_0_0j0 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t0
private theorem n8945_0_0j1 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t1
private theorem n8945_0_0j2 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t2
private theorem n8945_0_0j3 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t3
private theorem n8945_0_0j5 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t5
private theorem n8945_0_0j6 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8945_0_0v (fun _ => activeSpan134) n8945_0_0t6
private theorem n8945_0_0j7 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t7
private theorem n8945_0_0j8 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t8
private theorem n8945_0_0j9 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8945_0_0v (by simp) n8945_0_0t9
private theorem n8945_0_0j4 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8945_valid endpointValue8946_valid endpointPass8945_4
private theorem n8945_0_0j10 : SpanFeatureComponent (atomOwner ⟨8945,by decide⟩) 134 (⟨95269039,141557760,by decide,by decide⟩ : ℚ) (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8945_valid endpointValue8946_valid endpointPass8945_10
theorem atomReplay8945 : Numerics.SpanFeatureBounds (atomOwner ⟨8945,by decide⟩) (atomSpan ⟨8945,by decide⟩) (atomLeft ⟨8945,by decide⟩) (atomRight ⟨8945,by decide⟩) := by
  have hs : atomSpan ⟨8945,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8945,by decide⟩ = (⟨95269039,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8945,by decide⟩ = (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8945_0_0j0
  · exact n8945_0_0j1
  · exact n8945_0_0j2
  · exact n8945_0_0j3
  · exact n8945_0_0j4
  · exact n8945_0_0j5
  · exact n8945_0_0j6
  · exact n8945_0_0j7
  · exact n8945_0_0j8
  · exact n8945_0_0j9
  · exact n8945_0_0j10
private theorem n8946_0_0j0 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t0
private theorem n8946_0_0j1 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t1
private theorem n8946_0_0j2 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t2
private theorem n8946_0_0j3 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t3
private theorem n8946_0_0j5 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t5
private theorem n8946_0_0j6 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8946_0_0v (fun _ => activeSpan134) n8946_0_0t6
private theorem n8946_0_0j7 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t7
private theorem n8946_0_0j8 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t8
private theorem n8946_0_0j9 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8946_0_0v (by simp) n8946_0_0t9
private theorem n8946_0_0j4 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8946_valid endpointValue8947_valid endpointPass8946_4
private theorem n8946_0_0j10 : SpanFeatureComponent (atomOwner ⟨8946,by decide⟩) 134 (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) (⟨28228667,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8946_valid endpointValue8947_valid endpointPass8946_10
theorem atomReplay8946 : Numerics.SpanFeatureBounds (atomOwner ⟨8946,by decide⟩) (atomSpan ⟨8946,by decide⟩) (atomLeft ⟨8946,by decide⟩) (atomRight ⟨8946,by decide⟩) := by
  have hs : atomSpan ⟨8946,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8946,by decide⟩ = (⟨30486526579,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8946,by decide⟩ = (⟨28228667,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8946_0_0j0
  · exact n8946_0_0j1
  · exact n8946_0_0j2
  · exact n8946_0_0j3
  · exact n8946_0_0j4
  · exact n8946_0_0j5
  · exact n8946_0_0j6
  · exact n8946_0_0j7
  · exact n8946_0_0j8
  · exact n8946_0_0j9
  · exact n8946_0_0j10
private theorem n8947_0_0j0 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t0
private theorem n8947_0_0j1 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t1
private theorem n8947_0_0j2 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t2
private theorem n8947_0_0j3 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t3
private theorem n8947_0_0j5 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t5
private theorem n8947_0_0j6 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8947_0_0v (fun _ => activeSpan134) n8947_0_0t6
private theorem n8947_0_0j7 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t7
private theorem n8947_0_0j8 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t8
private theorem n8947_0_0j9 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8947_0_0v (by simp) n8947_0_0t9
private theorem n8947_0_0j4 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8947_valid endpointValue8948_valid endpointPass8947_4
private theorem n8947_0_0j10 : SpanFeatureComponent (atomOwner ⟨8947,by decide⟩) 134 (⟨28228667,41943040,by decide,by decide⟩ : ℚ) (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8947_valid endpointValue8948_valid endpointPass8947_10
theorem atomReplay8947 : Numerics.SpanFeatureBounds (atomOwner ⟨8947,by decide⟩) (atomSpan ⟨8947,by decide⟩) (atomLeft ⟨8947,by decide⟩) (atomRight ⟨8947,by decide⟩) := by
  have hs : atomSpan ⟨8947,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8947,by decide⟩ = (⟨28228667,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8947,by decide⟩ = (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8947_0_0j0
  · exact n8947_0_0j1
  · exact n8947_0_0j2
  · exact n8947_0_0j3
  · exact n8947_0_0j4
  · exact n8947_0_0j5
  · exact n8947_0_0j6
  · exact n8947_0_0j7
  · exact n8947_0_0j8
  · exact n8947_0_0j9
  · exact n8947_0_0j10
private theorem n8948_0_0j0 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t0
private theorem n8948_0_0j1 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t1
private theorem n8948_0_0j2 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t2
private theorem n8948_0_0j3 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t3
private theorem n8948_0_0j5 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t5
private theorem n8948_0_0j6 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8948_0_0v (fun _ => activeSpan134) n8948_0_0t6
private theorem n8948_0_0j7 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t7
private theorem n8948_0_0j8 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t8
private theorem n8948_0_0j9 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8948_0_0v (by simp) n8948_0_0t9
private theorem n8948_0_0j4 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8948_valid endpointValue8949_valid endpointPass8948_4
private theorem n8948_0_0j10 : SpanFeatureComponent (atomOwner ⟨8948,by decide⟩) 134 (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) (⟨59546537,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8948_valid endpointValue8949_valid endpointPass8948_10
theorem atomReplay8948 : Numerics.SpanFeatureBounds (atomOwner ⟨8948,by decide⟩) (atomSpan ⟨8948,by decide⟩) (atomLeft ⟨8948,by decide⟩) (atomRight ⟨8948,by decide⟩) := by
  have hs : atomSpan ⟨8948,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8948,by decide⟩ = (⟨30487393817,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8948,by decide⟩ = (⟨59546537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8948_0_0j0
  · exact n8948_0_0j1
  · exact n8948_0_0j2
  · exact n8948_0_0j3
  · exact n8948_0_0j4
  · exact n8948_0_0j5
  · exact n8948_0_0j6
  · exact n8948_0_0j7
  · exact n8948_0_0j8
  · exact n8948_0_0j9
  · exact n8948_0_0j10
private theorem n8949_0_0j0 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t0
private theorem n8949_0_0j1 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t1
private theorem n8949_0_0j2 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t2
private theorem n8949_0_0j3 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t3
private theorem n8949_0_0j5 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t5
private theorem n8949_0_0j6 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8949_0_0v (fun _ => activeSpan134) n8949_0_0t6
private theorem n8949_0_0j7 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t7
private theorem n8949_0_0j8 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t8
private theorem n8949_0_0j9 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8949_0_0v (by simp) n8949_0_0t9
private theorem n8949_0_0j4 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8949_valid endpointValue8950_valid endpointPass8949_4
private theorem n8949_0_0j10 : SpanFeatureComponent (atomOwner ⟨8949,by decide⟩) 134 (⟨59546537,88473600,by decide,by decide⟩ : ℚ) (⟨225838961,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8949_valid endpointValue8950_valid endpointPass8949_10
theorem atomReplay8949 : Numerics.SpanFeatureBounds (atomOwner ⟨8949,by decide⟩) (atomSpan ⟨8949,by decide⟩) (atomLeft ⟨8949,by decide⟩) (atomRight ⟨8949,by decide⟩) := by
  have hs : atomSpan ⟨8949,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8949,by decide⟩ = (⟨59546537,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8949,by decide⟩ = (⟨225838961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8949_0_0j0
  · exact n8949_0_0j1
  · exact n8949_0_0j2
  · exact n8949_0_0j3
  · exact n8949_0_0j4
  · exact n8949_0_0j5
  · exact n8949_0_0j6
  · exact n8949_0_0j7
  · exact n8949_0_0j8
  · exact n8949_0_0j9
  · exact n8949_0_0j10
private theorem n8950_0_0j0 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t0
private theorem n8950_0_0j1 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t1
private theorem n8950_0_0j2 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t2
private theorem n8950_0_0j3 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t3
private theorem n8950_0_0j5 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t5
private theorem n8950_0_0j6 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8950_0_0v (fun _ => activeSpan134) n8950_0_0t6
private theorem n8950_0_0j7 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t7
private theorem n8950_0_0j8 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t8
private theorem n8950_0_0j9 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8950_0_0v (by simp) n8950_0_0t9
private theorem n8950_0_0j4 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8950_valid endpointValue8951_valid endpointPass8950_4
private theorem n8950_0_0j10 : SpanFeatureComponent (atomOwner ⟨8950,by decide⟩) 134 (⟨225838961,335544320,by decide,by decide⟩ : ℚ) (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8950_valid endpointValue8951_valid endpointPass8950_10
theorem atomReplay8950 : Numerics.SpanFeatureBounds (atomOwner ⟨8950,by decide⟩) (atomSpan ⟨8950,by decide⟩) (atomLeft ⟨8950,by decide⟩) (atomRight ⟨8950,by decide⟩) := by
  have hs : atomSpan ⟨8950,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8950,by decide⟩ = (⟨225838961,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8950,by decide⟩ = (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8950_0_0j0
  · exact n8950_0_0j1
  · exact n8950_0_0j2
  · exact n8950_0_0j3
  · exact n8950_0_0j4
  · exact n8950_0_0j5
  · exact n8950_0_0j6
  · exact n8950_0_0j7
  · exact n8950_0_0j8
  · exact n8950_0_0j9
  · exact n8950_0_0j10
private theorem n8951_0_0j0 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t0
private theorem n8951_0_0j1 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t1
private theorem n8951_0_0j2 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t2
private theorem n8951_0_0j3 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t3
private theorem n8951_0_0j5 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t5
private theorem n8951_0_0j6 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8951_0_0v (fun _ => activeSpan134) n8951_0_0t6
private theorem n8951_0_0j7 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t7
private theorem n8951_0_0j8 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t8
private theorem n8951_0_0j9 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8951_0_0v (by simp) n8951_0_0t9
private theorem n8951_0_0j4 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8951_valid endpointValue8952_valid endpointPass8951_4
private theorem n8951_0_0j10 : SpanFeatureComponent (atomOwner ⟨8951,by decide⟩) 134 (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8951_valid endpointValue8952_valid endpointPass8951_10
theorem atomReplay8951 : Numerics.SpanFeatureBounds (atomOwner ⟨8951,by decide⟩) (atomSpan ⟨8951,by decide⟩) (atomLeft ⟨8951,by decide⟩) (atomRight ⟨8951,by decide⟩) := by
  have hs : atomSpan ⟨8951,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8951,by decide⟩ = (⟨3811086523,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8951,by decide⟩ = (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8951_0_0j0
  · exact n8951_0_0j1
  · exact n8951_0_0j2
  · exact n8951_0_0j3
  · exact n8951_0_0j4
  · exact n8951_0_0j5
  · exact n8951_0_0j6
  · exact n8951_0_0j7
  · exact n8951_0_0j8
  · exact n8951_0_0j9
  · exact n8951_0_0j10
private theorem n8952_0_0j0 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t0
private theorem n8952_0_0j1 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t1
private theorem n8952_0_0j2 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t2
private theorem n8952_0_0j3 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t3
private theorem n8952_0_0j5 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t5
private theorem n8952_0_0j6 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8952_0_0v (fun _ => activeSpan134) n8952_0_0t6
private theorem n8952_0_0j7 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t7
private theorem n8952_0_0j8 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t8
private theorem n8952_0_0j9 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8952_0_0v (by simp) n8952_0_0t9
private theorem n8952_0_0j4 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8952_valid endpointValue8953_valid endpointPass8952_4
private theorem n8952_0_0j10 : SpanFeatureComponent (atomOwner ⟨8952,by decide⟩) 134 (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) (⟨17644419,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8952_valid endpointValue8953_valid endpointPass8952_10
theorem atomReplay8952 : Numerics.SpanFeatureBounds (atomOwner ⟨8952,by decide⟩) (atomSpan ⟨8952,by decide⟩) (atomLeft ⟨8952,by decide⟩) (atomRight ⟨8952,by decide⟩) := by
  have hs : atomSpan ⟨8952,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8952,by decide⟩ = (⟨6097824857,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8952,by decide⟩ = (⟨17644419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8952_0_0j0
  · exact n8952_0_0j1
  · exact n8952_0_0j2
  · exact n8952_0_0j3
  · exact n8952_0_0j4
  · exact n8952_0_0j5
  · exact n8952_0_0j6
  · exact n8952_0_0j7
  · exact n8952_0_0j8
  · exact n8952_0_0j9
  · exact n8952_0_0j10
private theorem n8953_0_0j0 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t0
private theorem n8953_0_0j1 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t1
private theorem n8953_0_0j2 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t2
private theorem n8953_0_0j3 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t3
private theorem n8953_0_0j5 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t5
private theorem n8953_0_0j6 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8953_0_0v (fun _ => activeSpan134) n8953_0_0t6
private theorem n8953_0_0j7 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t7
private theorem n8953_0_0j8 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t8
private theorem n8953_0_0j9 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8953_0_0v (by simp) n8953_0_0t9
private theorem n8953_0_0j4 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8953_valid endpointValue8954_valid endpointPass8953_4
private theorem n8953_0_0j10 : SpanFeatureComponent (atomOwner ⟨8953,by decide⟩) 134 (⟨17644419,26214400,by decide,by decide⟩ : ℚ) (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8953_valid endpointValue8954_valid endpointPass8953_10
theorem atomReplay8953 : Numerics.SpanFeatureBounds (atomOwner ⟨8953,by decide⟩) (atomSpan ⟨8953,by decide⟩) (atomLeft ⟨8953,by decide⟩) (atomRight ⟨8953,by decide⟩) := by
  have hs : atomSpan ⟨8953,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8953,by decide⟩ = (⟨17644419,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8953,by decide⟩ = (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8953_0_0j0
  · exact n8953_0_0j1
  · exact n8953_0_0j2
  · exact n8953_0_0j3
  · exact n8953_0_0j4
  · exact n8953_0_0j5
  · exact n8953_0_0j6
  · exact n8953_0_0j7
  · exact n8953_0_0j8
  · exact n8953_0_0j9
  · exact n8953_0_0j10
private theorem n8954_0_0j0 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t0
private theorem n8954_0_0j1 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t1
private theorem n8954_0_0j2 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t2
private theorem n8954_0_0j3 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t3
private theorem n8954_0_0j5 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t5
private theorem n8954_0_0j6 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8954_0_0v (fun _ => activeSpan134) n8954_0_0t6
private theorem n8954_0_0j7 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t7
private theorem n8954_0_0j8 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t8
private theorem n8954_0_0j9 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8954_0_0v (by simp) n8954_0_0t9
private theorem n8954_0_0j4 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8954_valid endpointValue8955_valid endpointPass8954_4
private theorem n8954_0_0j10 : SpanFeatureComponent (atomOwner ⟨8954,by decide⟩) 134 (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8954_valid endpointValue8955_valid endpointPass8954_10
theorem atomReplay8954 : Numerics.SpanFeatureBounds (atomOwner ⟨8954,by decide⟩) (atomSpan ⟨8954,by decide⟩) (atomLeft ⟨8954,by decide⟩) (atomRight ⟨8954,by decide⟩) := by
  have hs : atomSpan ⟨8954,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8954,by decide⟩ = (⟨30489987419,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8954,by decide⟩ = (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8954_0_0j0
  · exact n8954_0_0j1
  · exact n8954_0_0j2
  · exact n8954_0_0j3
  · exact n8954_0_0j4
  · exact n8954_0_0j5
  · exact n8954_0_0j6
  · exact n8954_0_0j7
  · exact n8954_0_0j8
  · exact n8954_0_0j9
  · exact n8954_0_0j10
private theorem n8955_0_0j0 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t0
private theorem n8955_0_0j1 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t1
private theorem n8955_0_0j2 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t2
private theorem n8955_0_0j3 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t3
private theorem n8955_0_0j5 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t5
private theorem n8955_0_0j6 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8955_0_0v (fun _ => activeSpan134) n8955_0_0t6
private theorem n8955_0_0j7 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t7
private theorem n8955_0_0j8 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t8
private theorem n8955_0_0j9 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8955_0_0v (by simp) n8955_0_0t9
private theorem n8955_0_0j4 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8955_valid endpointValue8956_valid endpointPass8955_4
private theorem n8955_0_0j10 : SpanFeatureComponent (atomOwner ⟨8955,by decide⟩) 134 (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8955_valid endpointValue8956_valid endpointPass8955_10
theorem atomReplay8955 : Numerics.SpanFeatureBounds (atomOwner ⟨8955,by decide⟩) (atomSpan ⟨8955,by decide⟩) (atomLeft ⟨8955,by decide⟩) (atomRight ⟨8955,by decide⟩) := by
  have hs : atomSpan ⟨8955,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8955,by decide⟩ = (⟨762260461,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8955,by decide⟩ = (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8955_0_0j0
  · exact n8955_0_0j1
  · exact n8955_0_0j2
  · exact n8955_0_0j3
  · exact n8955_0_0j4
  · exact n8955_0_0j5
  · exact n8955_0_0j6
  · exact n8955_0_0j7
  · exact n8955_0_0j8
  · exact n8955_0_0j9
  · exact n8955_0_0j10
private theorem n8956_0_0j0 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t0
private theorem n8956_0_0j1 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t1
private theorem n8956_0_0j2 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t2
private theorem n8956_0_0j3 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t3
private theorem n8956_0_0j5 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t5
private theorem n8956_0_0j6 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8956_0_0v (fun _ => activeSpan134) n8956_0_0t6
private theorem n8956_0_0j7 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t7
private theorem n8956_0_0j8 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t8
private theorem n8956_0_0j9 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8956_0_0v (by simp) n8956_0_0t9
private theorem n8956_0_0j4 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8956_valid endpointValue8957_valid endpointPass8956_4
private theorem n8956_0_0j10 : SpanFeatureComponent (atomOwner ⟨8956,by decide⟩) 134 (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) (⟨23263,34560,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8956_valid endpointValue8957_valid endpointPass8956_10
theorem atomReplay8956 : Numerics.SpanFeatureBounds (atomOwner ⟨8956,by decide⟩) (atomSpan ⟨8956,by decide⟩) (atomLeft ⟨8956,by decide⟩) (atomRight ⟨8956,by decide⟩) := by
  have hs : atomSpan ⟨8956,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8956,by decide⟩ = (⟨1129290707,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8956,by decide⟩ = (⟨23263,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8956_0_0j0
  · exact n8956_0_0j1
  · exact n8956_0_0j2
  · exact n8956_0_0j3
  · exact n8956_0_0j4
  · exact n8956_0_0j5
  · exact n8956_0_0j6
  · exact n8956_0_0j7
  · exact n8956_0_0j8
  · exact n8956_0_0j9
  · exact n8956_0_0j10
private theorem n8957_0_0j0 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t0
private theorem n8957_0_0j1 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t1
private theorem n8957_0_0j2 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t2
private theorem n8957_0_0j3 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t3
private theorem n8957_0_0j5 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t5
private theorem n8957_0_0j6 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8957_0_0v (fun _ => activeSpan134) n8957_0_0t6
private theorem n8957_0_0j7 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t7
private theorem n8957_0_0j8 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t8
private theorem n8957_0_0j9 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8957_0_0v (by simp) n8957_0_0t9
private theorem n8957_0_0j4 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8957_valid endpointValue8958_valid endpointPass8957_4
private theorem n8957_0_0j10 : SpanFeatureComponent (atomOwner ⟨8957,by decide⟩) 134 (⟨23263,34560,by decide,by decide⟩ : ℚ) (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8957_valid endpointValue8958_valid endpointPass8957_10
theorem atomReplay8957 : Numerics.SpanFeatureBounds (atomOwner ⟨8957,by decide⟩) (atomSpan ⟨8957,by decide⟩) (atomLeft ⟨8957,by decide⟩) (atomRight ⟨8957,by decide⟩) := by
  have hs : atomSpan ⟨8957,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8957,by decide⟩ = (⟨23263,34560,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8957,by decide⟩ = (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8957_0_0j0
  · exact n8957_0_0j1
  · exact n8957_0_0j2
  · exact n8957_0_0j3
  · exact n8957_0_0j4
  · exact n8957_0_0j5
  · exact n8957_0_0j6
  · exact n8957_0_0j7
  · exact n8957_0_0j8
  · exact n8957_0_0j9
  · exact n8957_0_0j10
private theorem n8958_0_0j0 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t0
private theorem n8958_0_0j1 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t1
private theorem n8958_0_0j2 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t2
private theorem n8958_0_0j3 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t3
private theorem n8958_0_0j5 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t5
private theorem n8958_0_0j6 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8958_0_0v (fun _ => activeSpan134) n8958_0_0t6
private theorem n8958_0_0j7 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t7
private theorem n8958_0_0j8 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t8
private theorem n8958_0_0j9 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8958_0_0v (by simp) n8958_0_0t9
private theorem n8958_0_0j4 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8958_valid endpointValue8959_valid endpointPass8958_4
private theorem n8958_0_0j10 : SpanFeatureComponent (atomOwner ⟨8958,by decide⟩) 134 (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) (⟨141167309,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8958_valid endpointValue8959_valid endpointPass8958_10
theorem atomReplay8958 : Numerics.SpanFeatureBounds (atomOwner ⟨8958,by decide⟩) (atomSpan ⟨8958,by decide⟩) (atomLeft ⟨8958,by decide⟩) (atomRight ⟨8958,by decide⟩) := by
  have hs : atomSpan ⟨8958,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8958,by decide⟩ = (⟨30491709247,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8958,by decide⟩ = (⟨141167309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8958_0_0j0
  · exact n8958_0_0j1
  · exact n8958_0_0j2
  · exact n8958_0_0j3
  · exact n8958_0_0j4
  · exact n8958_0_0j5
  · exact n8958_0_0j6
  · exact n8958_0_0j7
  · exact n8958_0_0j8
  · exact n8958_0_0j9
  · exact n8958_0_0j10
private theorem n8959_0_0j0 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t0
private theorem n8959_0_0j1 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t1
private theorem n8959_0_0j2 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t2
private theorem n8959_0_0j3 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t3
private theorem n8959_0_0j5 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t5
private theorem n8959_0_0j6 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes134) n8959_0_0v (fun _ => activeSpan134) n8959_0_0t6
private theorem n8959_0_0j7 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t7
private theorem n8959_0_0j8 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t8
private theorem n8959_0_0j9 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n8959_0_0v (by simp) n8959_0_0t9
private theorem n8959_0_0j4 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion141.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue8959_valid endpointValue8960_valid endpointPass8959_4
private theorem n8959_0_0j10 : SpanFeatureComponent (atomOwner ⟨8959,by decide⟩) 134 (⟨141167309,209715200,by decide,by decide⟩ : ℚ) (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion389.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue8959_valid endpointValue8960_valid endpointPass8959_10
theorem atomReplay8959 : Numerics.SpanFeatureBounds (atomOwner ⟨8959,by decide⟩) (atomSpan ⟨8959,by decide⟩) (atomLeft ⟨8959,by decide⟩) (atomRight ⟨8959,by decide⟩) := by
  have hs : atomSpan ⟨8959,by decide⟩ = 134 := by decide +kernel
  have hl : atomLeft ⟨8959,by decide⟩ = (⟨141167309,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨8959,by decide⟩ = (⟨6098513569,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n8959_0_0j0
  · exact n8959_0_0j1
  · exact n8959_0_0j2
  · exact n8959_0_0j3
  · exact n8959_0_0j4
  · exact n8959_0_0j5
  · exact n8959_0_0j6
  · exact n8959_0_0j7
  · exact n8959_0_0j8
  · exact n8959_0_0j9
  · exact n8959_0_0j10

theorem replayPart279 : CoversIndices AtomReplayed 8928 8960 := by
  refine coversIndices_of_fin (P := AtomReplayed) 8928 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay8928
  · intro h
    exact atomReplay8929
  · intro h
    exact atomReplay8930
  · intro h
    exact atomReplay8931
  · intro h
    exact atomReplay8932
  · intro h
    exact atomReplay8933
  · intro h
    exact atomReplay8934
  · intro h
    exact atomReplay8935
  · intro h
    exact atomReplay8936
  · intro h
    exact atomReplay8937
  · intro h
    exact atomReplay8938
  · intro h
    exact atomReplay8939
  · intro h
    exact atomReplay8940
  · intro h
    exact atomReplay8941
  · intro h
    exact atomReplay8942
  · intro h
    exact atomReplay8943
  · intro h
    exact atomReplay8944
  · intro h
    exact atomReplay8945
  · intro h
    exact atomReplay8946
  · intro h
    exact atomReplay8947
  · intro h
    exact atomReplay8948
  · intro h
    exact atomReplay8949
  · intro h
    exact atomReplay8950
  · intro h
    exact atomReplay8951
  · intro h
    exact atomReplay8952
  · intro h
    exact atomReplay8953
  · intro h
    exact atomReplay8954
  · intro h
    exact atomReplay8955
  · intro h
    exact atomReplay8956
  · intro h
    exact atomReplay8957
  · intro h
    exact atomReplay8958
  · intro h
    exact atomReplay8959
end Frankl.CertificateFeature
