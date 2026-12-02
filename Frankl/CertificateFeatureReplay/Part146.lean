import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part146
import Frankl.CertificateFeatureReplay.Part144
import Frankl.CertificateActiveSets.Part031
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part016
import Frankl.CertificateDerivativeRegions.Part047
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n4672_0_0j0 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t0
private theorem n4672_0_0j1 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t1
private theorem n4672_0_0j2 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t2
private theorem n4672_0_0j3 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t3
private theorem n4672_0_0j5 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t5
private theorem n4672_0_0j6 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4672_0_0v (fun _ => activeSpan127) n4672_0_0t6
private theorem n4672_0_0j7 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t7
private theorem n4672_0_0j8 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t8
private theorem n4672_0_0j9 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4672_0_0v (by simp) n4672_0_0t9
private theorem n4672_0_0j4 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4672_valid endpointValue4673_valid endpointPass4672_4
private theorem n4672_0_0j10 : SpanFeatureComponent (atomOwner ⟨4672,by decide⟩) 127 (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4672_valid endpointValue4673_valid endpointPass4672_10
theorem atomReplay4672 : Numerics.SpanFeatureBounds (atomOwner ⟨4672,by decide⟩) (atomSpan ⟨4672,by decide⟩) (atomLeft ⟨4672,by decide⟩) (atomRight ⟨4672,by decide⟩) := by
  have hs : atomSpan ⟨4672,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4672,by decide⟩ = (⟨3614816881,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4672,by decide⟩ = (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4672_0_0j0
  · exact n4672_0_0j1
  · exact n4672_0_0j2
  · exact n4672_0_0j3
  · exact n4672_0_0j4
  · exact n4672_0_0j5
  · exact n4672_0_0j6
  · exact n4672_0_0j7
  · exact n4672_0_0j8
  · exact n4672_0_0j9
  · exact n4672_0_0j10
private theorem n4673_0_0j0 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t0
private theorem n4673_0_0j1 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t1
private theorem n4673_0_0j2 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t2
private theorem n4673_0_0j3 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t3
private theorem n4673_0_0j5 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t5
private theorem n4673_0_0j6 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4673_0_0v (fun _ => activeSpan127) n4673_0_0t6
private theorem n4673_0_0j7 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t7
private theorem n4673_0_0j8 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t8
private theorem n4673_0_0j9 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4673_0_0v (by simp) n4673_0_0t9
private theorem n4673_0_0j4 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4673_valid endpointValue4674_valid endpointPass4673_4
private theorem n4673_0_0j10 : SpanFeatureComponent (atomOwner ⟨4673,by decide⟩) 127 (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) (⟨32687,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4673_valid endpointValue4674_valid endpointPass4673_10
theorem atomReplay4673 : Numerics.SpanFeatureBounds (atomOwner ⟨4673,by decide⟩) (atomSpan ⟨4673,by decide⟩) (atomLeft ⟨4673,by decide⟩) (atomRight ⟨4673,by decide⟩) := by
  have hs : atomSpan ⟨4673,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4673,by decide⟩ = (⟨1156758025,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4673,by decide⟩ = (⟨32687,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4673_0_0j0
  · exact n4673_0_0j1
  · exact n4673_0_0j2
  · exact n4673_0_0j3
  · exact n4673_0_0j4
  · exact n4673_0_0j5
  · exact n4673_0_0j6
  · exact n4673_0_0j7
  · exact n4673_0_0j8
  · exact n4673_0_0j9
  · exact n4673_0_0j10
private theorem n4674_0_0j0 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t0
private theorem n4674_0_0j1 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t1
private theorem n4674_0_0j2 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t2
private theorem n4674_0_0j3 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t3
private theorem n4674_0_0j5 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t5
private theorem n4674_0_0j6 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4674_0_0v (fun _ => activeSpan127) n4674_0_0t6
private theorem n4674_0_0j7 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t7
private theorem n4674_0_0j8 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t8
private theorem n4674_0_0j9 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4674_0_0v (by simp) n4674_0_0t9
private theorem n4674_0_0j4 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4674_valid endpointValue4675_valid endpointPass4674_4
private theorem n4674_0_0j10 : SpanFeatureComponent (atomOwner ⟨4674,by decide⟩) 127 (⟨32687,51200,by decide,by decide⟩ : ℚ) (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4674_valid endpointValue4675_valid endpointPass4674_10
theorem atomReplay4674 : Numerics.SpanFeatureBounds (atomOwner ⟨4674,by decide⟩) (atomSpan ⟨4674,by decide⟩) (atomLeft ⟨4674,by decide⟩) (atomRight ⟨4674,by decide⟩) := by
  have hs : atomSpan ⟨4674,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4674,by decide⟩ = (⟨32687,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4674,by decide⟩ = (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4674_0_0j0
  · exact n4674_0_0j1
  · exact n4674_0_0j2
  · exact n4674_0_0j3
  · exact n4674_0_0j4
  · exact n4674_0_0j5
  · exact n4674_0_0j6
  · exact n4674_0_0j7
  · exact n4674_0_0j8
  · exact n4674_0_0j9
  · exact n4674_0_0j10
private theorem n4675_0_0j0 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t0
private theorem n4675_0_0j1 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t1
private theorem n4675_0_0j2 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t2
private theorem n4675_0_0j3 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t3
private theorem n4675_0_0j5 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t5
private theorem n4675_0_0j6 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4675_0_0v (fun _ => activeSpan127) n4675_0_0t6
private theorem n4675_0_0j7 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t7
private theorem n4675_0_0j8 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t8
private theorem n4675_0_0j9 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4675_0_0v (by simp) n4675_0_0t9
private theorem n4675_0_0j4 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4675_valid endpointValue4676_valid endpointPass4675_4
private theorem n4675_0_0j10 : SpanFeatureComponent (atomOwner ⟨4675,by decide⟩) 127 (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4675_valid endpointValue4676_valid endpointPass4675_10
theorem atomReplay4675 : Numerics.SpanFeatureBounds (atomOwner ⟨4675,by decide⟩) (atomSpan ⟨4675,by decide⟩) (atomLeft ⟨4675,by decide⟩) (atomRight ⟨4675,by decide⟩) := by
  have hs : atomSpan ⟨4675,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4675,by decide⟩ = (⟨28919780063,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4675,by decide⟩ = (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4675_0_0j0
  · exact n4675_0_0j1
  · exact n4675_0_0j2
  · exact n4675_0_0j3
  · exact n4675_0_0j4
  · exact n4675_0_0j5
  · exact n4675_0_0j6
  · exact n4675_0_0j7
  · exact n4675_0_0j8
  · exact n4675_0_0j9
  · exact n4675_0_0j10
private theorem n4676_0_0j0 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t0
private theorem n4676_0_0j1 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t1
private theorem n4676_0_0j2 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t2
private theorem n4676_0_0j3 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t3
private theorem n4676_0_0j5 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t5
private theorem n4676_0_0j6 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4676_0_0v (fun _ => activeSpan127) n4676_0_0t6
private theorem n4676_0_0j7 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t7
private theorem n4676_0_0j8 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t8
private theorem n4676_0_0j9 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4676_0_0v (by simp) n4676_0_0t9
private theorem n4676_0_0j4 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4676_valid endpointValue4677_valid endpointPass4676_4
private theorem n4676_0_0j10 : SpanFeatureComponent (atomOwner ⟨4676,by decide⟩) 127 (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4676_valid endpointValue4677_valid endpointPass4676_10
theorem atomReplay4676 : Numerics.SpanFeatureBounds (atomOwner ⟨4676,by decide⟩) (atomSpan ⟨4676,by decide⟩) (atomLeft ⟨4676,by decide⟩) (atomRight ⟨4676,by decide⟩) := by
  have hs : atomSpan ⟨4676,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4676,by decide⟩ = (⟨3615024239,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4676,by decide⟩ = (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4676_0_0j0
  · exact n4676_0_0j1
  · exact n4676_0_0j2
  · exact n4676_0_0j3
  · exact n4676_0_0j4
  · exact n4676_0_0j5
  · exact n4676_0_0j6
  · exact n4676_0_0j7
  · exact n4676_0_0j8
  · exact n4676_0_0j9
  · exact n4676_0_0j10
private theorem n4677_0_0j0 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t0
private theorem n4677_0_0j1 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t1
private theorem n4677_0_0j2 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t2
private theorem n4677_0_0j3 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t3
private theorem n4677_0_0j5 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t5
private theorem n4677_0_0j6 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4677_0_0v (fun _ => activeSpan127) n4677_0_0t6
private theorem n4677_0_0j7 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t7
private theorem n4677_0_0j8 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t8
private theorem n4677_0_0j9 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4677_0_0v (by simp) n4677_0_0t9
private theorem n4677_0_0j4 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4677_valid endpointValue4678_valid endpointPass4677_4
private theorem n4677_0_0j10 : SpanFeatureComponent (atomOwner ⟨4677,by decide⟩) 127 (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) (⟨90378187,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4677_valid endpointValue4678_valid endpointPass4677_10
theorem atomReplay4677 : Numerics.SpanFeatureBounds (atomOwner ⟨4677,by decide⟩) (atomSpan ⟨4677,by decide⟩) (atomLeft ⟨4677,by decide⟩) (atomRight ⟨4677,by decide⟩) := by
  have hs : atomSpan ⟨4677,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4677,by decide⟩ = (⟨1071133599,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4677,by decide⟩ = (⟨90378187,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4677_0_0j0
  · exact n4677_0_0j1
  · exact n4677_0_0j2
  · exact n4677_0_0j3
  · exact n4677_0_0j4
  · exact n4677_0_0j5
  · exact n4677_0_0j6
  · exact n4677_0_0j7
  · exact n4677_0_0j8
  · exact n4677_0_0j9
  · exact n4677_0_0j10
private theorem n4678_0_0j0 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t0
private theorem n4678_0_0j1 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t1
private theorem n4678_0_0j2 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t2
private theorem n4678_0_0j3 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t3
private theorem n4678_0_0j5 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t5
private theorem n4678_0_0j6 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4678_0_0v (fun _ => activeSpan127) n4678_0_0t6
private theorem n4678_0_0j7 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t7
private theorem n4678_0_0j8 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t8
private theorem n4678_0_0j9 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4678_0_0v (by simp) n4678_0_0t9
private theorem n4678_0_0j4 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4678_valid endpointValue4679_valid endpointPass4678_4
private theorem n4678_0_0j10 : SpanFeatureComponent (atomOwner ⟨4678,by decide⟩) 127 (⟨90378187,141557760,by decide,by decide⟩ : ℚ) (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4678_valid endpointValue4679_valid endpointPass4678_10
theorem atomReplay4678 : Numerics.SpanFeatureBounds (atomOwner ⟨4678,by decide⟩) (atomSpan ⟨4678,by decide⟩) (atomLeft ⟨4678,by decide⟩) (atomRight ⟨4678,by decide⟩) := by
  have hs : atomSpan ⟨4678,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4678,by decide⟩ = (⟨90378187,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4678,by decide⟩ = (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4678_0_0j0
  · exact n4678_0_0j1
  · exact n4678_0_0j2
  · exact n4678_0_0j3
  · exact n4678_0_0j4
  · exact n4678_0_0j5
  · exact n4678_0_0j6
  · exact n4678_0_0j7
  · exact n4678_0_0j8
  · exact n4678_0_0j9
  · exact n4678_0_0j10
private theorem n4679_0_0j0 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t0
private theorem n4679_0_0j1 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t1
private theorem n4679_0_0j2 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t2
private theorem n4679_0_0j3 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t3
private theorem n4679_0_0j5 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t5
private theorem n4679_0_0j6 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4679_0_0v (fun _ => activeSpan127) n4679_0_0t6
private theorem n4679_0_0j7 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t7
private theorem n4679_0_0j8 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t8
private theorem n4679_0_0j9 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4679_0_0v (by simp) n4679_0_0t9
private theorem n4679_0_0j4 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4679_valid endpointValue4680_valid endpointPass4679_4
private theorem n4679_0_0j10 : SpanFeatureComponent (atomOwner ⟨4679,by decide⟩) 127 (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) (⟨133897423,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4679_valid endpointValue4680_valid endpointPass4679_10
theorem atomReplay4679 : Numerics.SpanFeatureBounds (atomOwner ⟨4679,by decide⟩) (atomSpan ⟨4679,by decide⟩) (atomLeft ⟨4679,by decide⟩) (atomRight ⟨4679,by decide⟩) := by
  have hs : atomSpan ⟨4679,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4679,by decide⟩ = (⟨28921431907,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4679,by decide⟩ = (⟨133897423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4679_0_0j0
  · exact n4679_0_0j1
  · exact n4679_0_0j2
  · exact n4679_0_0j3
  · exact n4679_0_0j4
  · exact n4679_0_0j5
  · exact n4679_0_0j6
  · exact n4679_0_0j7
  · exact n4679_0_0j8
  · exact n4679_0_0j9
  · exact n4679_0_0j10
private theorem n4680_0_0j0 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t0
private theorem n4680_0_0j1 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t1
private theorem n4680_0_0j2 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t2
private theorem n4680_0_0j3 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t3
private theorem n4680_0_0j5 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t5
private theorem n4680_0_0j6 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4680_0_0v (fun _ => activeSpan127) n4680_0_0t6
private theorem n4680_0_0j7 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t7
private theorem n4680_0_0j8 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t8
private theorem n4680_0_0j9 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4680_0_0v (by simp) n4680_0_0t9
private theorem n4680_0_0j4 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4680_valid endpointValue4681_valid endpointPass4680_4
private theorem n4680_0_0j10 : SpanFeatureComponent (atomOwner ⟨4680,by decide⟩) 127 (⟨133897423,209715200,by decide,by decide⟩ : ℚ) (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4680_valid endpointValue4681_valid endpointPass4680_10
theorem atomReplay4680 : Numerics.SpanFeatureBounds (atomOwner ⟨4680,by decide⟩) (atomSpan ⟨4680,by decide⟩) (atomLeft ⟨4680,by decide⟩) (atomRight ⟨4680,by decide⟩) := by
  have hs : atomSpan ⟨4680,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4680,by decide⟩ = (⟨133897423,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4680,by decide⟩ = (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4680_0_0j0
  · exact n4680_0_0j1
  · exact n4680_0_0j2
  · exact n4680_0_0j3
  · exact n4680_0_0j4
  · exact n4680_0_0j5
  · exact n4680_0_0j6
  · exact n4680_0_0j7
  · exact n4680_0_0j8
  · exact n4680_0_0j9
  · exact n4680_0_0j10
private theorem n4681_0_0j0 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t0
private theorem n4681_0_0j1 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t1
private theorem n4681_0_0j2 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t2
private theorem n4681_0_0j3 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t3
private theorem n4681_0_0j5 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t5
private theorem n4681_0_0j6 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4681_0_0v (fun _ => activeSpan127) n4681_0_0t6
private theorem n4681_0_0j7 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t7
private theorem n4681_0_0j8 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t8
private theorem n4681_0_0j9 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4681_0_0v (by simp) n4681_0_0t9
private theorem n4681_0_0j4 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4681_valid endpointValue4682_valid endpointPass4681_4
private theorem n4681_0_0j10 : SpanFeatureComponent (atomOwner ⟨4681,by decide⟩) 127 (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) (⟨56489579,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4681_valid endpointValue4682_valid endpointPass4681_10
theorem atomReplay4681 : Numerics.SpanFeatureBounds (atomOwner ⟨4681,by decide⟩) (atomSpan ⟨4681,by decide⟩) (atomLeft ⟨4681,by decide⟩) (atomRight ⟨4681,by decide⟩) := by
  have hs : atomSpan ⟨4681,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4681,by decide⟩ = (⟨28922254217,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4681,by decide⟩ = (⟨56489579,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4681_0_0j0
  · exact n4681_0_0j1
  · exact n4681_0_0j2
  · exact n4681_0_0j3
  · exact n4681_0_0j4
  · exact n4681_0_0j5
  · exact n4681_0_0j6
  · exact n4681_0_0j7
  · exact n4681_0_0j8
  · exact n4681_0_0j9
  · exact n4681_0_0j10
private theorem n4682_0_0j0 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t0
private theorem n4682_0_0j1 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t1
private theorem n4682_0_0j2 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t2
private theorem n4682_0_0j3 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t3
private theorem n4682_0_0j5 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t5
private theorem n4682_0_0j6 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4682_0_0v (fun _ => activeSpan127) n4682_0_0t6
private theorem n4682_0_0j7 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t7
private theorem n4682_0_0j8 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t8
private theorem n4682_0_0j9 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4682_0_0v (by simp) n4682_0_0t9
private theorem n4682_0_0j4 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4682_valid endpointValue4683_valid endpointPass4682_4
private theorem n4682_0_0j10 : SpanFeatureComponent (atomOwner ⟨4682,by decide⟩) 127 (⟨56489579,88473600,by decide,by decide⟩ : ℚ) (⟨214244993,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4682_valid endpointValue4683_valid endpointPass4682_10
theorem atomReplay4682 : Numerics.SpanFeatureBounds (atomOwner ⟨4682,by decide⟩) (atomSpan ⟨4682,by decide⟩) (atomLeft ⟨4682,by decide⟩) (atomRight ⟨4682,by decide⟩) := by
  have hs : atomSpan ⟨4682,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4682,by decide⟩ = (⟨56489579,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4682,by decide⟩ = (⟨214244993,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4682_0_0j0
  · exact n4682_0_0j1
  · exact n4682_0_0j2
  · exact n4682_0_0j3
  · exact n4682_0_0j4
  · exact n4682_0_0j5
  · exact n4682_0_0j6
  · exact n4682_0_0j7
  · exact n4682_0_0j8
  · exact n4682_0_0j9
  · exact n4682_0_0j10
private theorem n4683_0_0j0 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t0
private theorem n4683_0_0j1 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t1
private theorem n4683_0_0j2 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t2
private theorem n4683_0_0j3 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t3
private theorem n4683_0_0j5 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t5
private theorem n4683_0_0j6 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4683_0_0v (fun _ => activeSpan127) n4683_0_0t6
private theorem n4683_0_0j7 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t7
private theorem n4683_0_0j8 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t8
private theorem n4683_0_0j9 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4683_0_0v (by simp) n4683_0_0t9
private theorem n4683_0_0j4 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4683_valid endpointValue4684_valid endpointPass4683_4
private theorem n4683_0_0j10 : SpanFeatureComponent (atomOwner ⟨4683,by decide⟩) 127 (⟨214244993,335544320,by decide,by decide⟩ : ℚ) (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4683_valid endpointValue4684_valid endpointPass4683_10
theorem atomReplay4683 : Numerics.SpanFeatureBounds (atomOwner ⟨4683,by decide⟩) (atomSpan ⟨4683,by decide⟩) (atomLeft ⟨4683,by decide⟩) (atomRight ⟨4683,by decide⟩) := by
  have hs : atomSpan ⟨4683,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4683,by decide⟩ = (⟨214244993,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4683,by decide⟩ = (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4683_0_0j0
  · exact n4683_0_0j1
  · exact n4683_0_0j2
  · exact n4683_0_0j3
  · exact n4683_0_0j4
  · exact n4683_0_0j5
  · exact n4683_0_0j6
  · exact n4683_0_0j7
  · exact n4683_0_0j8
  · exact n4683_0_0j9
  · exact n4683_0_0j10
private theorem n4684_0_0j0 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t0
private theorem n4684_0_0j1 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t1
private theorem n4684_0_0j2 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t2
private theorem n4684_0_0j3 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t3
private theorem n4684_0_0j5 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t5
private theorem n4684_0_0j6 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4684_0_0v (fun _ => activeSpan127) n4684_0_0t6
private theorem n4684_0_0j7 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t7
private theorem n4684_0_0j8 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t8
private theorem n4684_0_0j9 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4684_0_0v (by simp) n4684_0_0t9
private theorem n4684_0_0j4 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4684_valid endpointValue4685_valid endpointPass4684_4
private theorem n4684_0_0j10 : SpanFeatureComponent (atomOwner ⟨4684,by decide⟩) 127 (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4684_valid endpointValue4685_valid endpointPass4684_10
theorem atomReplay4684 : Numerics.SpanFeatureBounds (atomOwner ⟨4684,by decide⟩) (atomSpan ⟨4684,by decide⟩) (atomLeft ⟨4684,by decide⟩) (atomRight ⟨4684,by decide⟩) := by
  have hs : atomSpan ⟨4684,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4684,by decide⟩ = (⟨3615435379,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4684,by decide⟩ = (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4684_0_0j0
  · exact n4684_0_0j1
  · exact n4684_0_0j2
  · exact n4684_0_0j3
  · exact n4684_0_0j4
  · exact n4684_0_0j5
  · exact n4684_0_0j6
  · exact n4684_0_0j7
  · exact n4684_0_0j8
  · exact n4684_0_0j9
  · exact n4684_0_0j10
private theorem n4685_0_0j0 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t0
private theorem n4685_0_0j1 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t1
private theorem n4685_0_0j2 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t2
private theorem n4685_0_0j3 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t3
private theorem n4685_0_0j5 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t5
private theorem n4685_0_0j6 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4685_0_0v (fun _ => activeSpan127) n4685_0_0t6
private theorem n4685_0_0j7 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t7
private theorem n4685_0_0j8 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t8
private theorem n4685_0_0j9 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4685_0_0v (by simp) n4685_0_0t9
private theorem n4685_0_0j4 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4685_valid endpointValue4686_valid endpointPass4685_4
private theorem n4685_0_0j10 : SpanFeatureComponent (atomOwner ⟨4685,by decide⟩) 127 (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) (⟨16738599,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4685_valid endpointValue4686_valid endpointPass4685_10
theorem atomReplay4685 : Numerics.SpanFeatureBounds (atomOwner ⟨4685,by decide⟩) (atomSpan ⟨4685,by decide⟩) (atomLeft ⟨4685,by decide⟩) (atomRight ⟨4685,by decide⟩) := by
  have hs : atomSpan ⟨4685,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4685,by decide⟩ = (⟨28923891373,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4685,by decide⟩ = (⟨16738599,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4685_0_0j0
  · exact n4685_0_0j1
  · exact n4685_0_0j2
  · exact n4685_0_0j3
  · exact n4685_0_0j4
  · exact n4685_0_0j5
  · exact n4685_0_0j6
  · exact n4685_0_0j7
  · exact n4685_0_0j8
  · exact n4685_0_0j9
  · exact n4685_0_0j10
private theorem n4686_0_0j0 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t0
private theorem n4686_0_0j1 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t1
private theorem n4686_0_0j2 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t2
private theorem n4686_0_0j3 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t3
private theorem n4686_0_0j5 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t5
private theorem n4686_0_0j6 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4686_0_0v (fun _ => activeSpan127) n4686_0_0t6
private theorem n4686_0_0j7 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t7
private theorem n4686_0_0j8 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t8
private theorem n4686_0_0j9 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4686_0_0v (by simp) n4686_0_0t9
private theorem n4686_0_0j4 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4686_valid endpointValue4687_valid endpointPass4686_4
private theorem n4686_0_0j10 : SpanFeatureComponent (atomOwner ⟨4686,by decide⟩) 127 (⟨16738599,26214400,by decide,by decide⟩ : ℚ) (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4686_valid endpointValue4687_valid endpointPass4686_10
theorem atomReplay4686 : Numerics.SpanFeatureBounds (atomOwner ⟨4686,by decide⟩) (atomSpan ⟨4686,by decide⟩) (atomLeft ⟨4686,by decide⟩) (atomRight ⟨4686,by decide⟩) := by
  have hs : atomSpan ⟨4686,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4686,by decide⟩ = (⟨16738599,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4686,by decide⟩ = (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4686_0_0j0
  · exact n4686_0_0j1
  · exact n4686_0_0j2
  · exact n4686_0_0j3
  · exact n4686_0_0j4
  · exact n4686_0_0j5
  · exact n4686_0_0j6
  · exact n4686_0_0j7
  · exact n4686_0_0j8
  · exact n4686_0_0j9
  · exact n4686_0_0j10
private theorem n4687_0_0j0 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t0
private theorem n4687_0_0j1 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t1
private theorem n4687_0_0j2 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t2
private theorem n4687_0_0j3 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t3
private theorem n4687_0_0j5 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t5
private theorem n4687_0_0j6 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4687_0_0v (fun _ => activeSpan127) n4687_0_0t6
private theorem n4687_0_0j7 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t7
private theorem n4687_0_0j8 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t8
private theorem n4687_0_0j9 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4687_0_0v (by simp) n4687_0_0t9
private theorem n4687_0_0j4 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4687_valid endpointValue4688_valid endpointPass4687_4
private theorem n4687_0_0j10 : SpanFeatureComponent (atomOwner ⟨4687,by decide⟩) 127 (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4687_valid endpointValue4688_valid endpointPass4687_10
theorem atomReplay4687 : Numerics.SpanFeatureBounds (atomOwner ⟨4687,by decide⟩) (atomSpan ⟨4687,by decide⟩) (atomLeft ⟨4687,by decide⟩) (atomRight ⟨4687,by decide⟩) := by
  have hs : atomSpan ⟨4687,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4687,by decide⟩ = (⟨28924706123,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4687,by decide⟩ = (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4687_0_0j0
  · exact n4687_0_0j1
  · exact n4687_0_0j2
  · exact n4687_0_0j3
  · exact n4687_0_0j4
  · exact n4687_0_0j5
  · exact n4687_0_0j6
  · exact n4687_0_0j7
  · exact n4687_0_0j8
  · exact n4687_0_0j9
  · exact n4687_0_0j10
private theorem n4688_0_0j0 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t0
private theorem n4688_0_0j1 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t1
private theorem n4688_0_0j2 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t2
private theorem n4688_0_0j3 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t3
private theorem n4688_0_0j5 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t5
private theorem n4688_0_0j6 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4688_0_0v (fun _ => activeSpan127) n4688_0_0t6
private theorem n4688_0_0j7 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t7
private theorem n4688_0_0j8 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t8
private theorem n4688_0_0j9 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4688_0_0v (by simp) n4688_0_0t9
private theorem n4688_0_0j4 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4688_valid endpointValue4689_valid endpointPass4688_4
private theorem n4688_0_0j10 : SpanFeatureComponent (atomOwner ⟨4688,by decide⟩) 127 (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4688_valid endpointValue4689_valid endpointPass4688_10
theorem atomReplay4688 : Numerics.SpanFeatureBounds (atomOwner ⟨4688,by decide⟩) (atomSpan ⟨4688,by decide⟩) (atomLeft ⟨4688,by decide⟩) (atomRight ⟨4688,by decide⟩) := by
  have hs : atomSpan ⟨4688,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4688,by decide⟩ = (⟨723127813,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4688,by decide⟩ = (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4688_0_0j0
  · exact n4688_0_0j1
  · exact n4688_0_0j2
  · exact n4688_0_0j3
  · exact n4688_0_0j4
  · exact n4688_0_0j5
  · exact n4688_0_0j6
  · exact n4688_0_0j7
  · exact n4688_0_0j8
  · exact n4688_0_0j9
  · exact n4688_0_0j10
private theorem n4689_0_0j0 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t0
private theorem n4689_0_0j1 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t1
private theorem n4689_0_0j2 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t2
private theorem n4689_0_0j3 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t3
private theorem n4689_0_0j5 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t5
private theorem n4689_0_0j6 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4689_0_0v (fun _ => activeSpan127) n4689_0_0t6
private theorem n4689_0_0j7 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t7
private theorem n4689_0_0j8 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t8
private theorem n4689_0_0j9 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4689_0_0v (by simp) n4689_0_0t9
private theorem n4689_0_0j4 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4689_valid endpointValue4690_valid endpointPass4689_4
private theorem n4689_0_0j10 : SpanFeatureComponent (atomOwner ⟨4689,by decide⟩) 127 (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) (⟨7061993,11059200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4689_valid endpointValue4690_valid endpointPass4689_10
theorem atomReplay4689 : Numerics.SpanFeatureBounds (atomOwner ⟨4689,by decide⟩) (atomSpan ⟨4689,by decide⟩) (atomLeft ⟨4689,by decide⟩) (atomRight ⟨4689,by decide⟩) := by
  have hs : atomSpan ⟨4689,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4689,by decide⟩ = (⟨1071315491,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4689,by decide⟩ = (⟨7061993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4689_0_0j0
  · exact n4689_0_0j1
  · exact n4689_0_0j2
  · exact n4689_0_0j3
  · exact n4689_0_0j4
  · exact n4689_0_0j5
  · exact n4689_0_0j6
  · exact n4689_0_0j7
  · exact n4689_0_0j8
  · exact n4689_0_0j9
  · exact n4689_0_0j10
private theorem n4690_0_0j0 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t0
private theorem n4690_0_0j1 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t1
private theorem n4690_0_0j2 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t2
private theorem n4690_0_0j3 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t3
private theorem n4690_0_0j5 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t5
private theorem n4690_0_0j6 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4690_0_0v (fun _ => activeSpan127) n4690_0_0t6
private theorem n4690_0_0j7 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t7
private theorem n4690_0_0j8 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t8
private theorem n4690_0_0j9 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4690_0_0v (by simp) n4690_0_0t9
private theorem n4690_0_0j4 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4690_valid endpointValue4691_valid endpointPass4690_4
private theorem n4690_0_0j10 : SpanFeatureComponent (atomOwner ⟨4690,by decide⟩) 127 (⟨7061993,11059200,by decide,by decide⟩ : ℚ) (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4690_valid endpointValue4691_valid endpointPass4690_10
theorem atomReplay4690 : Numerics.SpanFeatureBounds (atomOwner ⟨4690,by decide⟩) (atomSpan ⟨4690,by decide⟩) (atomLeft ⟨4690,by decide⟩) (atomRight ⟨4690,by decide⟩) := by
  have hs : atomSpan ⟨4690,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4690,by decide⟩ = (⟨7061993,11059200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4690,by decide⟩ = (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4690_0_0j0
  · exact n4690_0_0j1
  · exact n4690_0_0j2
  · exact n4690_0_0j3
  · exact n4690_0_0j4
  · exact n4690_0_0j5
  · exact n4690_0_0j6
  · exact n4690_0_0j7
  · exact n4690_0_0j8
  · exact n4690_0_0j9
  · exact n4690_0_0j10
private theorem n4691_0_0j0 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t0
private theorem n4691_0_0j1 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t1
private theorem n4691_0_0j2 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t2
private theorem n4691_0_0j3 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t3
private theorem n4691_0_0j5 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t5
private theorem n4691_0_0j6 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4691_0_0v (fun _ => activeSpan127) n4691_0_0t6
private theorem n4691_0_0j7 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t7
private theorem n4691_0_0j8 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t8
private theorem n4691_0_0j9 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4691_0_0v (by simp) n4691_0_0t9
private theorem n4691_0_0j4 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4691_valid endpointValue4692_valid endpointPass4691_4
private theorem n4691_0_0j10 : SpanFeatureComponent (atomOwner ⟨4691,by decide⟩) 127 (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) (⟨133920053,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4691_valid endpointValue4692_valid endpointPass4691_10
theorem atomReplay4691 : Numerics.SpanFeatureBounds (atomOwner ⟨4691,by decide⟩) (atomSpan ⟨4691,by decide⟩) (atomLeft ⟨4691,by decide⟩) (atomRight ⟨4691,by decide⟩) := by
  have hs : atomSpan ⟨4691,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4691,by decide⟩ = (⟨28926327727,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4691,by decide⟩ = (⟨133920053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4691_0_0j0
  · exact n4691_0_0j1
  · exact n4691_0_0j2
  · exact n4691_0_0j3
  · exact n4691_0_0j4
  · exact n4691_0_0j5
  · exact n4691_0_0j6
  · exact n4691_0_0j7
  · exact n4691_0_0j8
  · exact n4691_0_0j9
  · exact n4691_0_0j10
private theorem n4692_0_0j0 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t0
private theorem n4692_0_0j1 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t1
private theorem n4692_0_0j2 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t2
private theorem n4692_0_0j3 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t3
private theorem n4692_0_0j5 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t5
private theorem n4692_0_0j6 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4692_0_0v (fun _ => activeSpan127) n4692_0_0t6
private theorem n4692_0_0j7 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t7
private theorem n4692_0_0j8 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t8
private theorem n4692_0_0j9 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4692_0_0v (by simp) n4692_0_0t9
private theorem n4692_0_0j4 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4692_valid endpointValue4693_valid endpointPass4692_4
private theorem n4692_0_0j10 : SpanFeatureComponent (atomOwner ⟨4692,by decide⟩) 127 (⟨133920053,209715200,by decide,by decide⟩ : ℚ) (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4692_valid endpointValue4693_valid endpointPass4692_10
theorem atomReplay4692 : Numerics.SpanFeatureBounds (atomOwner ⟨4692,by decide⟩) (atomSpan ⟨4692,by decide⟩) (atomLeft ⟨4692,by decide⟩) (atomRight ⟨4692,by decide⟩) := by
  have hs : atomSpan ⟨4692,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4692,by decide⟩ = (⟨133920053,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4692,by decide⟩ = (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4692_0_0j0
  · exact n4692_0_0j1
  · exact n4692_0_0j2
  · exact n4692_0_0j3
  · exact n4692_0_0j4
  · exact n4692_0_0j5
  · exact n4692_0_0j6
  · exact n4692_0_0j7
  · exact n4692_0_0j8
  · exact n4692_0_0j9
  · exact n4692_0_0j10
private theorem n4693_0_0j0 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t0
private theorem n4693_0_0j1 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t1
private theorem n4693_0_0j2 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t2
private theorem n4693_0_0j3 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t3
private theorem n4693_0_0j5 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t5
private theorem n4693_0_0j6 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4693_0_0v (fun _ => activeSpan127) n4693_0_0t6
private theorem n4693_0_0j7 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t7
private theorem n4693_0_0j8 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t8
private theorem n4693_0_0j9 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4693_0_0v (by simp) n4693_0_0t9
private theorem n4693_0_0j4 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4693_valid endpointValue4694_valid endpointPass4693_4
private theorem n4693_0_0j10 : SpanFeatureComponent (atomOwner ⟨4693,by decide⟩) 127 (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) (⟨451992763,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4693_valid endpointValue4694_valid endpointPass4693_10
theorem atomReplay4693 : Numerics.SpanFeatureBounds (atomOwner ⟨4693,by decide⟩) (atomSpan ⟨4693,by decide⟩) (atomLeft ⟨4693,by decide⟩) (atomRight ⟨4693,by decide⟩) := by
  have hs : atomSpan ⟨4693,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4693,by decide⟩ = (⟨5785426897,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4693,by decide⟩ = (⟨451992763,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4693_0_0j0
  · exact n4693_0_0j1
  · exact n4693_0_0j2
  · exact n4693_0_0j3
  · exact n4693_0_0j4
  · exact n4693_0_0j5
  · exact n4693_0_0j6
  · exact n4693_0_0j7
  · exact n4693_0_0j8
  · exact n4693_0_0j9
  · exact n4693_0_0j10
private theorem n4694_0_0j0 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t0
private theorem n4694_0_0j1 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t1
private theorem n4694_0_0j2 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t2
private theorem n4694_0_0j3 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t3
private theorem n4694_0_0j5 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t5
private theorem n4694_0_0j6 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4694_0_0v (fun _ => activeSpan127) n4694_0_0t6
private theorem n4694_0_0j7 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t7
private theorem n4694_0_0j8 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t8
private theorem n4694_0_0j9 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4694_0_0v (by simp) n4694_0_0t9
private theorem n4694_0_0j4 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4694_valid endpointValue4695_valid endpointPass4694_4
private theorem n4694_0_0j10 : SpanFeatureComponent (atomOwner ⟨4694,by decide⟩) 127 (⟨451992763,707788800,by decide,by decide⟩ : ℚ) (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4694_valid endpointValue4695_valid endpointPass4694_10
theorem atomReplay4694 : Numerics.SpanFeatureBounds (atomOwner ⟨4694,by decide⟩) (atomSpan ⟨4694,by decide⟩) (atomLeft ⟨4694,by decide⟩) (atomRight ⟨4694,by decide⟩) := by
  have hs : atomSpan ⟨4694,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4694,by decide⟩ = (⟨451992763,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4694,by decide⟩ = (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4694_0_0j0
  · exact n4694_0_0j1
  · exact n4694_0_0j2
  · exact n4694_0_0j3
  · exact n4694_0_0j4
  · exact n4694_0_0j5
  · exact n4694_0_0j6
  · exact n4694_0_0j7
  · exact n4694_0_0j8
  · exact n4694_0_0j9
  · exact n4694_0_0j10
private theorem n4695_0_0j0 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t0
private theorem n4695_0_0j1 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t1
private theorem n4695_0_0j2 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t2
private theorem n4695_0_0j3 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t3
private theorem n4695_0_0j5 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t5
private theorem n4695_0_0j6 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4695_0_0v (fun _ => activeSpan127) n4695_0_0t6
private theorem n4695_0_0j7 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t7
private theorem n4695_0_0j8 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t8
private theorem n4695_0_0j9 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4695_0_0v (by simp) n4695_0_0t9
private theorem n4695_0_0j4 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4695_valid endpointValue4696_valid endpointPass4695_4
private theorem n4695_0_0j10 : SpanFeatureComponent (atomOwner ⟨4695,by decide⟩) 127 (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4695_valid endpointValue4696_valid endpointPass4695_10
theorem atomReplay4695 : Numerics.SpanFeatureBounds (atomOwner ⟨4695,by decide⟩) (atomSpan ⟨4695,by decide⟩) (atomLeft ⟨4695,by decide⟩) (atomRight ⟨4695,by decide⟩) := by
  have hs : atomSpan ⟨4695,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4695,by decide⟩ = (⟨1071405129,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4695,by decide⟩ = (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4695_0_0j0
  · exact n4695_0_0j1
  · exact n4695_0_0j2
  · exact n4695_0_0j3
  · exact n4695_0_0j4
  · exact n4695_0_0j5
  · exact n4695_0_0j6
  · exact n4695_0_0j7
  · exact n4695_0_0j8
  · exact n4695_0_0j9
  · exact n4695_0_0j10
private theorem n4696_0_0j0 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t0
private theorem n4696_0_0j1 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t1
private theorem n4696_0_0j2 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t2
private theorem n4696_0_0j3 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t3
private theorem n4696_0_0j5 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t5
private theorem n4696_0_0j6 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4696_0_0v (fun _ => activeSpan127) n4696_0_0t6
private theorem n4696_0_0j7 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t7
private theorem n4696_0_0j8 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t8
private theorem n4696_0_0j9 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4696_0_0v (by simp) n4696_0_0t9
private theorem n4696_0_0j4 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4696_valid endpointValue4697_valid endpointPass4696_4
private theorem n4696_0_0j10 : SpanFeatureComponent (atomOwner ⟨4696,by decide⟩) 127 (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4696_valid endpointValue4697_valid endpointPass4696_10
theorem atomReplay4696 : Numerics.SpanFeatureBounds (atomOwner ⟨4696,by decide⟩) (atomSpan ⟨4696,by decide⟩) (atomLeft ⟨4696,by decide⟩) (atomRight ⟨4696,by decide⟩) := by
  have hs : atomSpan ⟨4696,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4696,by decide⟩ = (⟨3616042429,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4696,by decide⟩ = (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4696_0_0j0
  · exact n4696_0_0j1
  · exact n4696_0_0j2
  · exact n4696_0_0j3
  · exact n4696_0_0j4
  · exact n4696_0_0j5
  · exact n4696_0_0j6
  · exact n4696_0_0j7
  · exact n4696_0_0j8
  · exact n4696_0_0j9
  · exact n4696_0_0j10
private theorem n4697_0_0j0 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t0
private theorem n4697_0_0j1 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t1
private theorem n4697_0_0j2 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t2
private theorem n4697_0_0j3 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t3
private theorem n4697_0_0j5 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t5
private theorem n4697_0_0j6 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4697_0_0v (fun _ => activeSpan127) n4697_0_0t6
private theorem n4697_0_0j7 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t7
private theorem n4697_0_0j8 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t8
private theorem n4697_0_0j9 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4697_0_0v (by simp) n4697_0_0t9
private theorem n4697_0_0j4 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4697_valid endpointValue4698_valid endpointPass4697_4
private theorem n4697_0_0j10 : SpanFeatureComponent (atomOwner ⟨4697,by decide⟩) 127 (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) (⟨83707,131072,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4697_valid endpointValue4698_valid endpointPass4697_10
theorem atomReplay4697 : Numerics.SpanFeatureBounds (atomOwner ⟨4697,by decide⟩) (atomSpan ⟨4697,by decide⟩) (atomLeft ⟨4697,by decide⟩) (atomRight ⟨4697,by decide⟩) := by
  have hs : atomSpan ⟨4697,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4697,by decide⟩ = (⟨28928739673,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4697,by decide⟩ = (⟨83707,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4697_0_0j0
  · exact n4697_0_0j1
  · exact n4697_0_0j2
  · exact n4697_0_0j3
  · exact n4697_0_0j4
  · exact n4697_0_0j5
  · exact n4697_0_0j6
  · exact n4697_0_0j7
  · exact n4697_0_0j8
  · exact n4697_0_0j9
  · exact n4697_0_0j10
private theorem n4698_0_0j0 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t0
private theorem n4698_0_0j1 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t1
private theorem n4698_0_0j2 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t2
private theorem n4698_0_0j3 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t3
private theorem n4698_0_0j5 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t5
private theorem n4698_0_0j6 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4698_0_0v (fun _ => activeSpan127) n4698_0_0t6
private theorem n4698_0_0j7 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t7
private theorem n4698_0_0j8 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t8
private theorem n4698_0_0j9 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4698_0_0v (by simp) n4698_0_0t9
private theorem n4698_0_0j4 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4698_valid endpointValue4699_valid endpointPass4698_4
private theorem n4698_0_0j10 : SpanFeatureComponent (atomOwner ⟨4698,by decide⟩) 127 (⟨83707,131072,by decide,by decide⟩ : ℚ) (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4698_valid endpointValue4699_valid endpointPass4698_10
theorem atomReplay4698 : Numerics.SpanFeatureBounds (atomOwner ⟨4698,by decide⟩) (atomSpan ⟨4698,by decide⟩) (atomLeft ⟨4698,by decide⟩) (atomRight ⟨4698,by decide⟩) := by
  have hs : atomSpan ⟨4698,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4698,by decide⟩ = (⟨83707,131072,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4698,by decide⟩ = (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4698_0_0j0
  · exact n4698_0_0j1
  · exact n4698_0_0j2
  · exact n4698_0_0j3
  · exact n4698_0_0j4
  · exact n4698_0_0j5
  · exact n4698_0_0j6
  · exact n4698_0_0j7
  · exact n4698_0_0j8
  · exact n4698_0_0j9
  · exact n4698_0_0j10
private theorem n4699_0_0j0 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t0
private theorem n4699_0_0j1 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t1
private theorem n4699_0_0j2 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t2
private theorem n4699_0_0j3 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t3
private theorem n4699_0_0j5 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t5
private theorem n4699_0_0j6 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4699_0_0v (fun _ => activeSpan127) n4699_0_0t6
private theorem n4699_0_0j7 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t7
private theorem n4699_0_0j8 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t8
private theorem n4699_0_0j9 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4699_0_0v (by simp) n4699_0_0t9
private theorem n4699_0_0j4 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4699_valid endpointValue4700_valid endpointPass4699_4
private theorem n4699_0_0j10 : SpanFeatureComponent (atomOwner ⟨4699,by decide⟩) 127 (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4699_valid endpointValue4700_valid endpointPass4699_10
theorem atomReplay4699 : Numerics.SpanFeatureBounds (atomOwner ⟨4699,by decide⟩) (atomSpan ⟨4699,by decide⟩) (atomLeft ⟨4699,by decide⟩) (atomRight ⟨4699,by decide⟩) := by
  have hs : atomSpan ⟨4699,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4699,by decide⟩ = (⟨28929538007,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4699,by decide⟩ = (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4699_0_0j0
  · exact n4699_0_0j1
  · exact n4699_0_0j2
  · exact n4699_0_0j3
  · exact n4699_0_0j4
  · exact n4699_0_0j5
  · exact n4699_0_0j6
  · exact n4699_0_0j7
  · exact n4699_0_0j8
  · exact n4699_0_0j9
  · exact n4699_0_0j10
private theorem n4700_0_0j0 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t0
private theorem n4700_0_0j1 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t1
private theorem n4700_0_0j2 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t2
private theorem n4700_0_0j3 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t3
private theorem n4700_0_0j5 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t5
private theorem n4700_0_0j6 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4700_0_0v (fun _ => activeSpan127) n4700_0_0t6
private theorem n4700_0_0j7 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t7
private theorem n4700_0_0j8 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t8
private theorem n4700_0_0j9 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4700_0_0v (by simp) n4700_0_0t9
private theorem n4700_0_0j4 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4700_valid endpointValue4701_valid endpointPass4700_4
private theorem n4700_0_0j10 : SpanFeatureComponent (atomOwner ⟨4700,by decide⟩) 127 (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4700_valid endpointValue4701_valid endpointPass4700_10
theorem atomReplay4700 : Numerics.SpanFeatureBounds (atomOwner ⟨4700,by decide⟩) (atomSpan ⟨4700,by decide⟩) (atomLeft ⟨4700,by decide⟩) (atomRight ⟨4700,by decide⟩) := by
  have hs : atomSpan ⟨4700,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4700,by decide⟩ = (⟨3616242011,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4700,by decide⟩ = (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4700_0_0j0
  · exact n4700_0_0j1
  · exact n4700_0_0j2
  · exact n4700_0_0j3
  · exact n4700_0_0j4
  · exact n4700_0_0j5
  · exact n4700_0_0j6
  · exact n4700_0_0j7
  · exact n4700_0_0j8
  · exact n4700_0_0j9
  · exact n4700_0_0j10
private theorem n4701_0_0j0 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t0
private theorem n4701_0_0j1 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t1
private theorem n4701_0_0j2 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t2
private theorem n4701_0_0j3 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t3
private theorem n4701_0_0j5 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t5
private theorem n4701_0_0j6 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4701_0_0v (fun _ => activeSpan127) n4701_0_0t6
private theorem n4701_0_0j7 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t7
private theorem n4701_0_0j8 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t8
private theorem n4701_0_0j9 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4701_0_0v (by simp) n4701_0_0t9
private theorem n4701_0_0j4 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4701_valid endpointValue4702_valid endpointPass4701_4
private theorem n4701_0_0j10 : SpanFeatureComponent (atomOwner ⟨4701,by decide⟩) 127 (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) (⟨452042657,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4701_valid endpointValue4702_valid endpointPass4701_10
theorem atomReplay4701 : Numerics.SpanFeatureBounds (atomOwner ⟨4701,by decide⟩) (atomSpan ⟨4701,by decide⟩) (atomLeft ⟨4701,by decide⟩) (atomRight ⟨4701,by decide⟩) := by
  have hs : atomSpan ⟨4701,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4701,by decide⟩ = (⟨1071493831,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4701,by decide⟩ = (⟨452042657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4701_0_0j0
  · exact n4701_0_0j1
  · exact n4701_0_0j2
  · exact n4701_0_0j3
  · exact n4701_0_0j4
  · exact n4701_0_0j5
  · exact n4701_0_0j6
  · exact n4701_0_0j7
  · exact n4701_0_0j8
  · exact n4701_0_0j9
  · exact n4701_0_0j10
private theorem n4702_0_0j0 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t0
private theorem n4702_0_0j1 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t1
private theorem n4702_0_0j2 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t2
private theorem n4702_0_0j3 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t3
private theorem n4702_0_0j5 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t5
private theorem n4702_0_0j6 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4702_0_0v (fun _ => activeSpan127) n4702_0_0t6
private theorem n4702_0_0j7 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t7
private theorem n4702_0_0j8 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t8
private theorem n4702_0_0j9 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4702_0_0v (by simp) n4702_0_0t9
private theorem n4702_0_0j4 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4702_valid endpointValue4703_valid endpointPass4702_4
private theorem n4702_0_0j10 : SpanFeatureComponent (atomOwner ⟨4702,by decide⟩) 127 (⟨452042657,707788800,by decide,by decide⟩ : ℚ) (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4702_valid endpointValue4703_valid endpointPass4702_10
theorem atomReplay4702 : Numerics.SpanFeatureBounds (atomOwner ⟨4702,by decide⟩) (atomSpan ⟨4702,by decide⟩) (atomLeft ⟨4702,by decide⟩) (atomRight ⟨4702,by decide⟩) := by
  have hs : atomSpan ⟨4702,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4702,by decide⟩ = (⟨452042657,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4702,by decide⟩ = (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4702_0_0j0
  · exact n4702_0_0j1
  · exact n4702_0_0j2
  · exact n4702_0_0j3
  · exact n4702_0_0j4
  · exact n4702_0_0j5
  · exact n4702_0_0j6
  · exact n4702_0_0j7
  · exact n4702_0_0j8
  · exact n4702_0_0j9
  · exact n4702_0_0j10
private theorem n4703_0_0j0 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t0
private theorem n4703_0_0j1 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t1
private theorem n4703_0_0j2 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t2
private theorem n4703_0_0j3 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t3
private theorem n4703_0_0j5 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t5
private theorem n4703_0_0j6 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes127) n4703_0_0v (fun _ => activeSpan127) n4703_0_0t6
private theorem n4703_0_0j7 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t7
private theorem n4703_0_0j8 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t8
private theorem n4703_0_0j9 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n4703_0_0v (by simp) n4703_0_0t9
private theorem n4703_0_0j4 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion134.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue4703_valid endpointValue4704_valid endpointPass4703_4
private theorem n4703_0_0j10 : SpanFeatureComponent (atomOwner ⟨4703,by decide⟩) 127 (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) (⟨133942227,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion382.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue4703_valid endpointValue4704_valid endpointPass4703_10
theorem atomReplay4703 : Numerics.SpanFeatureBounds (atomOwner ⟨4703,by decide⟩) (atomSpan ⟨4703,by decide⟩) (atomLeft ⟨4703,by decide⟩) (atomRight ⟨4703,by decide⟩) := by
  have hs : atomSpan ⟨4703,by decide⟩ = 127 := by decide +kernel
  have hl : atomLeft ⟨4703,by decide⟩ = (⟨5786225183,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨4703,by decide⟩ = (⟨133942227,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n4703_0_0j0
  · exact n4703_0_0j1
  · exact n4703_0_0j2
  · exact n4703_0_0j3
  · exact n4703_0_0j4
  · exact n4703_0_0j5
  · exact n4703_0_0j6
  · exact n4703_0_0j7
  · exact n4703_0_0j8
  · exact n4703_0_0j9
  · exact n4703_0_0j10

theorem replayPart146 : CoversIndices AtomReplayed 4672 4704 := by
  refine coversIndices_of_fin (P := AtomReplayed) 4672 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay4672
  · intro h
    exact atomReplay4673
  · intro h
    exact atomReplay4674
  · intro h
    exact atomReplay4675
  · intro h
    exact atomReplay4676
  · intro h
    exact atomReplay4677
  · intro h
    exact atomReplay4678
  · intro h
    exact atomReplay4679
  · intro h
    exact atomReplay4680
  · intro h
    exact atomReplay4681
  · intro h
    exact atomReplay4682
  · intro h
    exact atomReplay4683
  · intro h
    exact atomReplay4684
  · intro h
    exact atomReplay4685
  · intro h
    exact atomReplay4686
  · intro h
    exact atomReplay4687
  · intro h
    exact atomReplay4688
  · intro h
    exact atomReplay4689
  · intro h
    exact atomReplay4690
  · intro h
    exact atomReplay4691
  · intro h
    exact atomReplay4692
  · intro h
    exact atomReplay4693
  · intro h
    exact atomReplay4694
  · intro h
    exact atomReplay4695
  · intro h
    exact atomReplay4696
  · intro h
    exact atomReplay4697
  · intro h
    exact atomReplay4698
  · intro h
    exact atomReplay4699
  · intro h
    exact atomReplay4700
  · intro h
    exact atomReplay4701
  · intro h
    exact atomReplay4702
  · intro h
    exact atomReplay4703
end Frankl.CertificateFeature
