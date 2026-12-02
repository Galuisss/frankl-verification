import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part175
import Frankl.CertificateFeatureReplay.Part173
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n5600_0_0j0 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t0
private theorem n5600_0_0j1 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t1
private theorem n5600_0_0j2 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t2
private theorem n5600_0_0j3 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t3
private theorem n5600_0_0j5 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t5
private theorem n5600_0_0j6 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5600_0_0v (fun _ => activeSpan129) n5600_0_0t6
private theorem n5600_0_0j7 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t7
private theorem n5600_0_0j8 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t8
private theorem n5600_0_0j9 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5600_0_0v (by simp) n5600_0_0t9
private theorem n5600_0_0j4 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5600_valid endpointValue5601_valid endpointPass5600_4
private theorem n5600_0_0j10 : SpanFeatureComponent (atomOwner ⟨5600,by decide⟩) 129 (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5600_valid endpointValue5601_valid endpointPass5600_10
theorem atomReplay5600 : Numerics.SpanFeatureBounds (atomOwner ⟨5600,by decide⟩) (atomSpan ⟨5600,by decide⟩) (atomLeft ⟨5600,by decide⟩) (atomRight ⟨5600,by decide⟩) := by
  have hs : atomSpan ⟨5600,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5600,by decide⟩ = (⟨29245597127,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5600,by decide⟩ = (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5600_0_0j0
  · exact n5600_0_0j1
  · exact n5600_0_0j2
  · exact n5600_0_0j3
  · exact n5600_0_0j4
  · exact n5600_0_0j5
  · exact n5600_0_0j6
  · exact n5600_0_0j7
  · exact n5600_0_0j8
  · exact n5600_0_0j9
  · exact n5600_0_0j10
private theorem n5601_0_0j0 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t0
private theorem n5601_0_0j1 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t1
private theorem n5601_0_0j2 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t2
private theorem n5601_0_0j3 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t3
private theorem n5601_0_0j5 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t5
private theorem n5601_0_0j6 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5601_0_0v (fun _ => activeSpan129) n5601_0_0t6
private theorem n5601_0_0j7 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t7
private theorem n5601_0_0j8 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t8
private theorem n5601_0_0j9 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5601_0_0v (by simp) n5601_0_0t9
private theorem n5601_0_0j4 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5601_valid endpointValue5602_valid endpointPass5601_4
private theorem n5601_0_0j10 : SpanFeatureComponent (atomOwner ⟨5601,by decide⟩) 129 (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) (⟨216638571,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5601_valid endpointValue5602_valid endpointPass5601_10
theorem atomReplay5601 : Numerics.SpanFeatureBounds (atomOwner ⟨5601,by decide⟩) (atomSpan ⟨5601,by decide⟩) (atomLeft ⟨5601,by decide⟩) (atomRight ⟨5601,by decide⟩) := by
  have hs : atomSpan ⟨5601,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5601,by decide⟩ = (⟨3655737683,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5601,by decide⟩ = (⟨216638571,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5601_0_0j0
  · exact n5601_0_0j1
  · exact n5601_0_0j2
  · exact n5601_0_0j3
  · exact n5601_0_0j4
  · exact n5601_0_0j5
  · exact n5601_0_0j6
  · exact n5601_0_0j7
  · exact n5601_0_0j8
  · exact n5601_0_0j9
  · exact n5601_0_0j10
private theorem n5602_0_0j0 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t0
private theorem n5602_0_0j1 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t1
private theorem n5602_0_0j2 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t2
private theorem n5602_0_0j3 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t3
private theorem n5602_0_0j5 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t5
private theorem n5602_0_0j6 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5602_0_0v (fun _ => activeSpan129) n5602_0_0t6
private theorem n5602_0_0j7 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t7
private theorem n5602_0_0j8 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t8
private theorem n5602_0_0j9 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5602_0_0v (by simp) n5602_0_0t9
private theorem n5602_0_0j4 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5602_valid endpointValue5603_valid endpointPass5602_4
private theorem n5602_0_0j10 : SpanFeatureComponent (atomOwner ⟨5602,by decide⟩) 129 (⟨216638571,335544320,by decide,by decide⟩ : ℚ) (⟨456976781,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5602_valid endpointValue5603_valid endpointPass5602_10
theorem atomReplay5602 : Numerics.SpanFeatureBounds (atomOwner ⟨5602,by decide⟩) (atomSpan ⟨5602,by decide⟩) (atomLeft ⟨5602,by decide⟩) (atomRight ⟨5602,by decide⟩) := by
  have hs : atomSpan ⟨5602,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5602,by decide⟩ = (⟨216638571,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5602,by decide⟩ = (⟨456976781,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5602_0_0j0
  · exact n5602_0_0j1
  · exact n5602_0_0j2
  · exact n5602_0_0j3
  · exact n5602_0_0j4
  · exact n5602_0_0j5
  · exact n5602_0_0j6
  · exact n5602_0_0j7
  · exact n5602_0_0j8
  · exact n5602_0_0j9
  · exact n5602_0_0j10
private theorem n5603_0_0j0 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t0
private theorem n5603_0_0j1 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t1
private theorem n5603_0_0j2 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t2
private theorem n5603_0_0j3 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t3
private theorem n5603_0_0j5 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t5
private theorem n5603_0_0j6 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5603_0_0v (fun _ => activeSpan129) n5603_0_0t6
private theorem n5603_0_0j7 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t7
private theorem n5603_0_0j8 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t8
private theorem n5603_0_0j9 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5603_0_0v (by simp) n5603_0_0t9
private theorem n5603_0_0j4 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5603_valid endpointValue5604_valid endpointPass5603_4
private theorem n5603_0_0j10 : SpanFeatureComponent (atomOwner ⟨5603,by decide⟩) 129 (⟨456976781,707788800,by decide,by decide⟩ : ℚ) (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5603_valid endpointValue5604_valid endpointPass5603_10
theorem atomReplay5603 : Numerics.SpanFeatureBounds (atomOwner ⟨5603,by decide⟩) (atomSpan ⟨5603,by decide⟩) (atomLeft ⟨5603,by decide⟩) (atomRight ⟨5603,by decide⟩) := by
  have hs : atomSpan ⟨5603,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5603,by decide⟩ = (⟨456976781,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5603,by decide⟩ = (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5603_0_0j0
  · exact n5603_0_0j1
  · exact n5603_0_0j2
  · exact n5603_0_0j3
  · exact n5603_0_0j4
  · exact n5603_0_0j5
  · exact n5603_0_0j6
  · exact n5603_0_0j7
  · exact n5603_0_0j8
  · exact n5603_0_0j9
  · exact n5603_0_0j10
private theorem n5604_0_0j0 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t0
private theorem n5604_0_0j1 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t1
private theorem n5604_0_0j2 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t2
private theorem n5604_0_0j3 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t3
private theorem n5604_0_0j5 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t5
private theorem n5604_0_0j6 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5604_0_0v (fun _ => activeSpan129) n5604_0_0t6
private theorem n5604_0_0j7 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t7
private theorem n5604_0_0j8 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t8
private theorem n5604_0_0j9 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5604_0_0v (by simp) n5604_0_0t9
private theorem n5604_0_0j4 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5604_valid endpointValue5605_valid endpointPass5604_4
private theorem n5604_0_0j10 : SpanFeatureComponent (atomOwner ⟨5604,by decide⟩) 129 (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) (⟨135403387,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5604_valid endpointValue5605_valid endpointPass5604_10
theorem atomReplay5604 : Numerics.SpanFeatureBounds (atomOwner ⟨5604,by decide⟩) (atomSpan ⟨5604,by decide⟩) (atomLeft ⟨5604,by decide⟩) (atomRight ⟨5604,by decide⟩) := by
  have hs : atomSpan ⟨5604,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5604,by decide⟩ = (⟨5849364431,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5604,by decide⟩ = (⟨135403387,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5604_0_0j0
  · exact n5604_0_0j1
  · exact n5604_0_0j2
  · exact n5604_0_0j3
  · exact n5604_0_0j4
  · exact n5604_0_0j5
  · exact n5604_0_0j6
  · exact n5604_0_0j7
  · exact n5604_0_0j8
  · exact n5604_0_0j9
  · exact n5604_0_0j10
private theorem n5605_0_0j0 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t0
private theorem n5605_0_0j1 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t1
private theorem n5605_0_0j2 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t2
private theorem n5605_0_0j3 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t3
private theorem n5605_0_0j5 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t5
private theorem n5605_0_0j6 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5605_0_0v (fun _ => activeSpan129) n5605_0_0t6
private theorem n5605_0_0j7 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t7
private theorem n5605_0_0j8 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t8
private theorem n5605_0_0j9 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5605_0_0v (by simp) n5605_0_0t9
private theorem n5605_0_0j4 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5605_valid endpointValue5606_valid endpointPass5605_4
private theorem n5605_0_0j10 : SpanFeatureComponent (atomOwner ⟨5605,by decide⟩) 129 (⟨135403387,209715200,by decide,by decide⟩ : ℚ) (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5605_valid endpointValue5606_valid endpointPass5605_10
theorem atomReplay5605 : Numerics.SpanFeatureBounds (atomOwner ⟨5605,by decide⟩) (atomSpan ⟨5605,by decide⟩) (atomLeft ⟨5605,by decide⟩) (atomRight ⟨5605,by decide⟩) := by
  have hs : atomSpan ⟨5605,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5605,by decide⟩ = (⟨135403387,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5605,by decide⟩ = (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5605_0_0j0
  · exact n5605_0_0j1
  · exact n5605_0_0j2
  · exact n5605_0_0j3
  · exact n5605_0_0j4
  · exact n5605_0_0j5
  · exact n5605_0_0j6
  · exact n5605_0_0j7
  · exact n5605_0_0j8
  · exact n5605_0_0j9
  · exact n5605_0_0j10
private theorem n5606_0_0j0 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t0
private theorem n5606_0_0j1 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t1
private theorem n5606_0_0j2 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t2
private theorem n5606_0_0j3 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t3
private theorem n5606_0_0j5 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t5
private theorem n5606_0_0j6 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5606_0_0v (fun _ => activeSpan129) n5606_0_0t6
private theorem n5606_0_0j7 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t7
private theorem n5606_0_0j8 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t8
private theorem n5606_0_0j9 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5606_0_0v (by simp) n5606_0_0t9
private theorem n5606_0_0j4 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5606_valid endpointValue5607_valid endpointPass5606_4
private theorem n5606_0_0j10 : SpanFeatureComponent (atomOwner ⟨5606,by decide⟩) 129 (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) (⟨1428113,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5606_valid endpointValue5607_valid endpointPass5606_10
theorem atomReplay5606 : Numerics.SpanFeatureBounds (atomOwner ⟨5606,by decide⟩) (atomSpan ⟨5606,by decide⟩) (atomLeft ⟨5606,by decide⟩) (atomRight ⟨5606,by decide⟩) := by
  have hs : atomSpan ⟨5606,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5606,by decide⟩ = (⟨29247442289,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5606,by decide⟩ = (⟨1428113,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5606_0_0j0
  · exact n5606_0_0j1
  · exact n5606_0_0j2
  · exact n5606_0_0j3
  · exact n5606_0_0j4
  · exact n5606_0_0j5
  · exact n5606_0_0j6
  · exact n5606_0_0j7
  · exact n5606_0_0j8
  · exact n5606_0_0j9
  · exact n5606_0_0j10
private theorem n5607_0_0j0 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t0
private theorem n5607_0_0j1 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t1
private theorem n5607_0_0j2 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t2
private theorem n5607_0_0j3 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t3
private theorem n5607_0_0j5 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t5
private theorem n5607_0_0j6 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5607_0_0v (fun _ => activeSpan129) n5607_0_0t6
private theorem n5607_0_0j7 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t7
private theorem n5607_0_0j8 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t8
private theorem n5607_0_0j9 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5607_0_0v (by simp) n5607_0_0t9
private theorem n5607_0_0j4 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5607_valid endpointValue5608_valid endpointPass5607_4
private theorem n5607_0_0j10 : SpanFeatureComponent (atomOwner ⟨5607,by decide⟩) 129 (⟨1428113,2211840,by decide,by decide⟩ : ℚ) (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5607_valid endpointValue5608_valid endpointPass5607_10
theorem atomReplay5607 : Numerics.SpanFeatureBounds (atomOwner ⟨5607,by decide⟩) (atomSpan ⟨5607,by decide⟩) (atomLeft ⟨5607,by decide⟩) (atomRight ⟨5607,by decide⟩) := by
  have hs : atomSpan ⟨5607,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5607,by decide⟩ = (⟨1428113,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5607,by decide⟩ = (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5607_0_0j0
  · exact n5607_0_0j1
  · exact n5607_0_0j2
  · exact n5607_0_0j3
  · exact n5607_0_0j4
  · exact n5607_0_0j5
  · exact n5607_0_0j6
  · exact n5607_0_0j7
  · exact n5607_0_0j8
  · exact n5607_0_0j9
  · exact n5607_0_0j10
private theorem n5608_0_0j0 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t0
private theorem n5608_0_0j1 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t1
private theorem n5608_0_0j2 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t2
private theorem n5608_0_0j3 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t3
private theorem n5608_0_0j5 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t5
private theorem n5608_0_0j6 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5608_0_0v (fun _ => activeSpan129) n5608_0_0t6
private theorem n5608_0_0j7 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t7
private theorem n5608_0_0j8 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t8
private theorem n5608_0_0j9 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5608_0_0v (by simp) n5608_0_0t9
private theorem n5608_0_0j4 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5608_valid endpointValue5609_valid endpointPass5608_4
private theorem n5608_0_0j10 : SpanFeatureComponent (atomOwner ⟨5608,by decide⟩) 129 (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5608_valid endpointValue5609_valid endpointPass5608_10
theorem atomReplay5608 : Numerics.SpanFeatureBounds (atomOwner ⟨5608,by decide⟩) (atomSpan ⟨5608,by decide⟩) (atomLeft ⟨5608,by decide⟩) (atomRight ⟨5608,by decide⟩) := by
  have hs : atomSpan ⟨5608,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5608,by decide⟩ = (⟨1083261757,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5608,by decide⟩ = (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5608_0_0j0
  · exact n5608_0_0j1
  · exact n5608_0_0j2
  · exact n5608_0_0j3
  · exact n5608_0_0j4
  · exact n5608_0_0j5
  · exact n5608_0_0j6
  · exact n5608_0_0j7
  · exact n5608_0_0j8
  · exact n5608_0_0j9
  · exact n5608_0_0j10
private theorem n5609_0_0j0 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t0
private theorem n5609_0_0j1 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t1
private theorem n5609_0_0j2 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t2
private theorem n5609_0_0j3 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t3
private theorem n5609_0_0j5 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t5
private theorem n5609_0_0j6 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5609_0_0v (fun _ => activeSpan129) n5609_0_0t6
private theorem n5609_0_0j7 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t7
private theorem n5609_0_0j8 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t8
private theorem n5609_0_0j9 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5609_0_0v (by simp) n5609_0_0t9
private theorem n5609_0_0j4 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5609_valid endpointValue5610_valid endpointPass5609_4
private theorem n5609_0_0j10 : SpanFeatureComponent (atomOwner ⟨5609,by decide⟩) 129 (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5609_valid endpointValue5610_valid endpointPass5609_10
theorem atomReplay5609 : Numerics.SpanFeatureBounds (atomOwner ⟨5609,by decide⟩) (atomSpan ⟨5609,by decide⟩) (atomLeft ⟨5609,by decide⟩) (atomRight ⟨5609,by decide⟩) := by
  have hs : atomSpan ⟨5609,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5609,by decide⟩ = (⟨731209547,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5609,by decide⟩ = (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5609_0_0j0
  · exact n5609_0_0j1
  · exact n5609_0_0j2
  · exact n5609_0_0j3
  · exact n5609_0_0j4
  · exact n5609_0_0j5
  · exact n5609_0_0j6
  · exact n5609_0_0j7
  · exact n5609_0_0j8
  · exact n5609_0_0j9
  · exact n5609_0_0j10
private theorem n5610_0_0j0 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t0
private theorem n5610_0_0j1 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t1
private theorem n5610_0_0j2 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t2
private theorem n5610_0_0j3 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t3
private theorem n5610_0_0j5 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t5
private theorem n5610_0_0j6 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5610_0_0v (fun _ => activeSpan129) n5610_0_0t6
private theorem n5610_0_0j7 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t7
private theorem n5610_0_0j8 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t8
private theorem n5610_0_0j9 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5610_0_0v (by simp) n5610_0_0t9
private theorem n5610_0_0j4 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5610_valid endpointValue5611_valid endpointPass5610_4
private theorem n5610_0_0j10 : SpanFeatureComponent (atomOwner ⟨5610,by decide⟩) 129 (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) (⟨16926513,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5610_valid endpointValue5611_valid endpointPass5610_10
theorem atomReplay5610 : Numerics.SpanFeatureBounds (atomOwner ⟨5610,by decide⟩) (atomSpan ⟨5610,by decide⟩) (atomLeft ⟨5610,by decide⟩) (atomRight ⟨5610,by decide⟩) := by
  have hs : atomSpan ⟨5610,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5610,by decide⟩ = (⟨29248697557,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5610,by decide⟩ = (⟨16926513,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5610_0_0j0
  · exact n5610_0_0j1
  · exact n5610_0_0j2
  · exact n5610_0_0j3
  · exact n5610_0_0j4
  · exact n5610_0_0j5
  · exact n5610_0_0j6
  · exact n5610_0_0j7
  · exact n5610_0_0j8
  · exact n5610_0_0j9
  · exact n5610_0_0j10
private theorem n5611_0_0j0 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t0
private theorem n5611_0_0j1 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t1
private theorem n5611_0_0j2 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t2
private theorem n5611_0_0j3 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t3
private theorem n5611_0_0j5 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t5
private theorem n5611_0_0j6 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5611_0_0v (fun _ => activeSpan129) n5611_0_0t6
private theorem n5611_0_0j7 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t7
private theorem n5611_0_0j8 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t8
private theorem n5611_0_0j9 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5611_0_0v (by simp) n5611_0_0t9
private theorem n5611_0_0j4 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5611_valid endpointValue5612_valid endpointPass5611_4
private theorem n5611_0_0j10 : SpanFeatureComponent (atomOwner ⟨5611,by decide⟩) 129 (⟨16926513,26214400,by decide,by decide⟩ : ℚ) (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5611_valid endpointValue5612_valid endpointPass5611_10
theorem atomReplay5611 : Numerics.SpanFeatureBounds (atomOwner ⟨5611,by decide⟩) (atomSpan ⟨5611,by decide⟩) (atomLeft ⟨5611,by decide⟩) (atomRight ⟨5611,by decide⟩) := by
  have hs : atomSpan ⟨5611,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5611,by decide⟩ = (⟨16926513,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5611,by decide⟩ = (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5611_0_0j0
  · exact n5611_0_0j1
  · exact n5611_0_0j2
  · exact n5611_0_0j3
  · exact n5611_0_0j4
  · exact n5611_0_0j5
  · exact n5611_0_0j6
  · exact n5611_0_0j7
  · exact n5611_0_0j8
  · exact n5611_0_0j9
  · exact n5611_0_0j10
private theorem n5612_0_0j0 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t0
private theorem n5612_0_0j1 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t1
private theorem n5612_0_0j2 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t2
private theorem n5612_0_0j3 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t3
private theorem n5612_0_0j5 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t5
private theorem n5612_0_0j6 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5612_0_0v (fun _ => activeSpan129) n5612_0_0t6
private theorem n5612_0_0j7 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t7
private theorem n5612_0_0j8 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t8
private theorem n5612_0_0j9 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5612_0_0v (by simp) n5612_0_0t9
private theorem n5612_0_0j4 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5612_valid endpointValue5613_valid endpointPass5612_4
private theorem n5612_0_0j10 : SpanFeatureComponent (atomOwner ⟨5612,by decide⟩) 129 (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5612_valid endpointValue5613_valid endpointPass5612_10
theorem atomReplay5612 : Numerics.SpanFeatureBounds (atomOwner ⟨5612,by decide⟩) (atomSpan ⟨5612,by decide⟩) (atomLeft ⟨5612,by decide⟩) (atomRight ⟨5612,by decide⟩) := by
  have hs : atomSpan ⟨5612,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5612,by decide⟩ = (⟨5849866519,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5612,by decide⟩ = (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5612_0_0j0
  · exact n5612_0_0j1
  · exact n5612_0_0j2
  · exact n5612_0_0j3
  · exact n5612_0_0j4
  · exact n5612_0_0j5
  · exact n5612_0_0j6
  · exact n5612_0_0j7
  · exact n5612_0_0j8
  · exact n5612_0_0j9
  · exact n5612_0_0j10
private theorem n5613_0_0j0 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t0
private theorem n5613_0_0j1 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t1
private theorem n5613_0_0j2 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t2
private theorem n5613_0_0j3 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t3
private theorem n5613_0_0j5 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t5
private theorem n5613_0_0j6 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5613_0_0v (fun _ => activeSpan129) n5613_0_0t6
private theorem n5613_0_0j7 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t7
private theorem n5613_0_0j8 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t8
private theorem n5613_0_0j9 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5613_0_0v (by simp) n5613_0_0t9
private theorem n5613_0_0j4 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5613_valid endpointValue5614_valid endpointPass5613_4
private theorem n5613_0_0j10 : SpanFeatureComponent (atomOwner ⟨5613,by decide⟩) 129 (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) (⟨216666463,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5613_valid endpointValue5614_valid endpointPass5613_10
theorem atomReplay5613 : Numerics.SpanFeatureBounds (atomOwner ⟨5613,by decide⟩) (atomSpan ⟨5613,by decide⟩) (atomLeft ⟨5613,by decide⟩) (atomRight ⟨5613,by decide⟩) := by
  have hs : atomSpan ⟨5613,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5613,by decide⟩ = (⟨3656206493,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5613,by decide⟩ = (⟨216666463,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5613_0_0j0
  · exact n5613_0_0j1
  · exact n5613_0_0j2
  · exact n5613_0_0j3
  · exact n5613_0_0j4
  · exact n5613_0_0j5
  · exact n5613_0_0j6
  · exact n5613_0_0j7
  · exact n5613_0_0j8
  · exact n5613_0_0j9
  · exact n5613_0_0j10
private theorem n5614_0_0j0 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t0
private theorem n5614_0_0j1 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t1
private theorem n5614_0_0j2 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t2
private theorem n5614_0_0j3 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t3
private theorem n5614_0_0j5 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t5
private theorem n5614_0_0j6 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5614_0_0v (fun _ => activeSpan129) n5614_0_0t6
private theorem n5614_0_0j7 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t7
private theorem n5614_0_0j8 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t8
private theorem n5614_0_0j9 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5614_0_0v (by simp) n5614_0_0t9
private theorem n5614_0_0j4 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5614_valid endpointValue5615_valid endpointPass5614_4
private theorem n5614_0_0j10 : SpanFeatureComponent (atomOwner ⟨5614,by decide⟩) 129 (⟨216666463,335544320,by decide,by decide⟩ : ℚ) (⟨57129481,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5614_valid endpointValue5615_valid endpointPass5614_10
theorem atomReplay5614 : Numerics.SpanFeatureBounds (atomOwner ⟨5614,by decide⟩) (atomSpan ⟨5614,by decide⟩) (atomLeft ⟨5614,by decide⟩) (atomRight ⟨5614,by decide⟩) := by
  have hs : atomSpan ⟨5614,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5614,by decide⟩ = (⟨216666463,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5614,by decide⟩ = (⟨57129481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5614_0_0j0
  · exact n5614_0_0j1
  · exact n5614_0_0j2
  · exact n5614_0_0j3
  · exact n5614_0_0j4
  · exact n5614_0_0j5
  · exact n5614_0_0j6
  · exact n5614_0_0j7
  · exact n5614_0_0j8
  · exact n5614_0_0j9
  · exact n5614_0_0j10
private theorem n5615_0_0j0 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t0
private theorem n5615_0_0j1 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t1
private theorem n5615_0_0j2 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t2
private theorem n5615_0_0j3 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t3
private theorem n5615_0_0j5 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t5
private theorem n5615_0_0j6 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5615_0_0v (fun _ => activeSpan129) n5615_0_0t6
private theorem n5615_0_0j7 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t7
private theorem n5615_0_0j8 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t8
private theorem n5615_0_0j9 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5615_0_0v (by simp) n5615_0_0t9
private theorem n5615_0_0j4 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5615_valid endpointValue5616_valid endpointPass5615_4
private theorem n5615_0_0j10 : SpanFeatureComponent (atomOwner ⟨5615,by decide⟩) 129 (⟨57129481,88473600,by decide,by decide⟩ : ℚ) (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5615_valid endpointValue5616_valid endpointPass5615_10
theorem atomReplay5615 : Numerics.SpanFeatureBounds (atomOwner ⟨5615,by decide⟩) (atomSpan ⟨5615,by decide⟩) (atomLeft ⟨5615,by decide⟩) (atomRight ⟨5615,by decide⟩) := by
  have hs : atomSpan ⟨5615,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5615,by decide⟩ = (⟨57129481,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5615,by decide⟩ = (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5615_0_0j0
  · exact n5615_0_0j1
  · exact n5615_0_0j2
  · exact n5615_0_0j3
  · exact n5615_0_0j4
  · exact n5615_0_0j5
  · exact n5615_0_0j6
  · exact n5615_0_0j7
  · exact n5615_0_0j8
  · exact n5615_0_0j9
  · exact n5615_0_0j10
private theorem n5616_0_0j0 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t0
private theorem n5616_0_0j1 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t1
private theorem n5616_0_0j2 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t2
private theorem n5616_0_0j3 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t3
private theorem n5616_0_0j5 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t5
private theorem n5616_0_0j6 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5616_0_0v (fun _ => activeSpan129) n5616_0_0t6
private theorem n5616_0_0j7 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t7
private theorem n5616_0_0j8 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t8
private theorem n5616_0_0j9 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5616_0_0v (by simp) n5616_0_0t9
private theorem n5616_0_0j4 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5616_valid endpointValue5617_valid endpointPass5616_4
private theorem n5616_0_0j10 : SpanFeatureComponent (atomOwner ⟨5616,by decide⟩) 129 (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) (⟨5416841,8388608,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5616_valid endpointValue5617_valid endpointPass5616_10
theorem atomReplay5616 : Numerics.SpanFeatureBounds (atomOwner ⟨5616,by decide⟩) (atomSpan ⟨5616,by decide⟩) (atomLeft ⟨5616,by decide⟩) (atomRight ⟨5616,by decide⟩) := by
  have hs : atomSpan ⟨5616,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5616,by decide⟩ = (⟨29250617239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5616,by decide⟩ = (⟨5416841,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5616_0_0j0
  · exact n5616_0_0j1
  · exact n5616_0_0j2
  · exact n5616_0_0j3
  · exact n5616_0_0j4
  · exact n5616_0_0j5
  · exact n5616_0_0j6
  · exact n5616_0_0j7
  · exact n5616_0_0j8
  · exact n5616_0_0j9
  · exact n5616_0_0j10
private theorem n5617_0_0j0 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t0
private theorem n5617_0_0j1 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t1
private theorem n5617_0_0j2 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t2
private theorem n5617_0_0j3 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t3
private theorem n5617_0_0j5 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t5
private theorem n5617_0_0j6 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5617_0_0v (fun _ => activeSpan129) n5617_0_0t6
private theorem n5617_0_0j7 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t7
private theorem n5617_0_0j8 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t8
private theorem n5617_0_0j9 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5617_0_0v (by simp) n5617_0_0t9
private theorem n5617_0_0j4 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5617_valid endpointValue5618_valid endpointPass5617_4
private theorem n5617_0_0j10 : SpanFeatureComponent (atomOwner ⟨5617,by decide⟩) 129 (⟨5416841,8388608,by decide,by decide⟩ : ℚ) (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5617_valid endpointValue5618_valid endpointPass5617_10
theorem atomReplay5617 : Numerics.SpanFeatureBounds (atomOwner ⟨5617,by decide⟩) (atomSpan ⟨5617,by decide⟩) (atomLeft ⟨5617,by decide⟩) (atomRight ⟨5617,by decide⟩) := by
  have hs : atomSpan ⟨5617,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5617,by decide⟩ = (⟨5416841,8388608,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5617,by decide⟩ = (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5617_0_0j0
  · exact n5617_0_0j1
  · exact n5617_0_0j2
  · exact n5617_0_0j3
  · exact n5617_0_0j4
  · exact n5617_0_0j5
  · exact n5617_0_0j6
  · exact n5617_0_0j7
  · exact n5617_0_0j8
  · exact n5617_0_0j9
  · exact n5617_0_0j10
private theorem n5618_0_0j0 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t0
private theorem n5618_0_0j1 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t1
private theorem n5618_0_0j2 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t2
private theorem n5618_0_0j3 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t3
private theorem n5618_0_0j5 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t5
private theorem n5618_0_0j6 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5618_0_0v (fun _ => activeSpan129) n5618_0_0t6
private theorem n5618_0_0j7 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t7
private theorem n5618_0_0j8 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t8
private theorem n5618_0_0j9 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5618_0_0v (by simp) n5618_0_0t9
private theorem n5618_0_0j4 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5618_valid endpointValue5619_valid endpointPass5618_4
private theorem n5618_0_0j10 : SpanFeatureComponent (atomOwner ⟨5618,by decide⟩) 129 (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) (⟨91411229,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5618_valid endpointValue5619_valid endpointPass5618_10
theorem atomReplay5618 : Numerics.SpanFeatureBounds (atomOwner ⟨5618,by decide⟩) (atomSpan ⟨5618,by decide⟩) (atomLeft ⟨5618,by decide⟩) (atomRight ⟨5618,by decide⟩) := by
  have hs : atomSpan ⟨5618,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5618,by decide⟩ = (⟨29251266749,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5618,by decide⟩ = (⟨91411229,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5618_0_0j0
  · exact n5618_0_0j1
  · exact n5618_0_0j2
  · exact n5618_0_0j3
  · exact n5618_0_0j4
  · exact n5618_0_0j5
  · exact n5618_0_0j6
  · exact n5618_0_0j7
  · exact n5618_0_0j8
  · exact n5618_0_0j9
  · exact n5618_0_0j10
private theorem n5619_0_0j0 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t0
private theorem n5619_0_0j1 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t1
private theorem n5619_0_0j2 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t2
private theorem n5619_0_0j3 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t3
private theorem n5619_0_0j5 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t5
private theorem n5619_0_0j6 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5619_0_0v (fun _ => activeSpan129) n5619_0_0t6
private theorem n5619_0_0j7 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t7
private theorem n5619_0_0j8 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t8
private theorem n5619_0_0j9 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5619_0_0v (by simp) n5619_0_0t9
private theorem n5619_0_0j4 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5619_valid endpointValue5620_valid endpointPass5619_4
private theorem n5619_0_0j10 : SpanFeatureComponent (atomOwner ⟨5619,by decide⟩) 129 (⟨91411229,141557760,by decide,by decide⟩ : ℚ) (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5619_valid endpointValue5620_valid endpointPass5619_10
theorem atomReplay5619 : Numerics.SpanFeatureBounds (atomOwner ⟨5619,by decide⟩) (atomSpan ⟨5619,by decide⟩) (atomLeft ⟨5619,by decide⟩) (atomRight ⟨5619,by decide⟩) := by
  have hs : atomSpan ⟨5619,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5619,by decide⟩ = (⟨91411229,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5619,by decide⟩ = (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5619_0_0j0
  · exact n5619_0_0j1
  · exact n5619_0_0j2
  · exact n5619_0_0j3
  · exact n5619_0_0j4
  · exact n5619_0_0j5
  · exact n5619_0_0j6
  · exact n5619_0_0j7
  · exact n5619_0_0j8
  · exact n5619_0_0j9
  · exact n5619_0_0j10
private theorem n5620_0_0j0 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t0
private theorem n5620_0_0j1 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t1
private theorem n5620_0_0j2 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t2
private theorem n5620_0_0j3 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t3
private theorem n5620_0_0j5 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t5
private theorem n5620_0_0j6 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5620_0_0v (fun _ => activeSpan129) n5620_0_0t6
private theorem n5620_0_0j7 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t7
private theorem n5620_0_0j8 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t8
private theorem n5620_0_0j9 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5620_0_0v (by simp) n5620_0_0t9
private theorem n5620_0_0j4 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5620_valid endpointValue5621_valid endpointPass5620_4
private theorem n5620_0_0j10 : SpanFeatureComponent (atomOwner ⟨5620,by decide⟩) 129 (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5620_valid endpointValue5621_valid endpointPass5620_10
theorem atomReplay5620 : Numerics.SpanFeatureBounds (atomOwner ⟨5620,by decide⟩) (atomSpan ⟨5620,by decide⟩) (atomLeft ⟨5620,by decide⟩) (atomRight ⟨5620,by decide⟩) := by
  have hs : atomSpan ⟨5620,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5620,by decide⟩ = (⟨1083404481,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5620,by decide⟩ = (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5620_0_0j0
  · exact n5620_0_0j1
  · exact n5620_0_0j2
  · exact n5620_0_0j3
  · exact n5620_0_0j4
  · exact n5620_0_0j5
  · exact n5620_0_0j6
  · exact n5620_0_0j7
  · exact n5620_0_0j8
  · exact n5620_0_0j9
  · exact n5620_0_0j10
private theorem n5621_0_0j0 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t0
private theorem n5621_0_0j1 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t1
private theorem n5621_0_0j2 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t2
private theorem n5621_0_0j3 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t3
private theorem n5621_0_0j5 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t5
private theorem n5621_0_0j6 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5621_0_0v (fun _ => activeSpan129) n5621_0_0t6
private theorem n5621_0_0j7 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t7
private theorem n5621_0_0j8 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t8
private theorem n5621_0_0j9 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5621_0_0v (by simp) n5621_0_0t9
private theorem n5621_0_0j4 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5621_valid endpointValue5622_valid endpointPass5621_4
private theorem n5621_0_0j10 : SpanFeatureComponent (atomOwner ⟨5621,by decide⟩) 129 (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5621_valid endpointValue5622_valid endpointPass5621_10
theorem atomReplay5621 : Numerics.SpanFeatureBounds (atomOwner ⟨5621,by decide⟩) (atomSpan ⟨5621,by decide⟩) (atomLeft ⟨5621,by decide⟩) (atomRight ⟨5621,by decide⟩) := by
  have hs : atomSpan ⟨5621,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5621,by decide⟩ = (⟨3656531233,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5621,by decide⟩ = (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5621_0_0j0
  · exact n5621_0_0j1
  · exact n5621_0_0j2
  · exact n5621_0_0j3
  · exact n5621_0_0j4
  · exact n5621_0_0j5
  · exact n5621_0_0j6
  · exact n5621_0_0j7
  · exact n5621_0_0j8
  · exact n5621_0_0j9
  · exact n5621_0_0j10
private theorem n5622_0_0j0 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t0
private theorem n5622_0_0j1 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t1
private theorem n5622_0_0j2 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t2
private theorem n5622_0_0j3 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t3
private theorem n5622_0_0j5 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t5
private theorem n5622_0_0j6 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5622_0_0v (fun _ => activeSpan129) n5622_0_0t6
private theorem n5622_0_0j7 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t7
private theorem n5622_0_0j8 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t8
private theorem n5622_0_0j9 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5622_0_0v (by simp) n5622_0_0t9
private theorem n5622_0_0j4 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5622_valid endpointValue5623_valid endpointPass5622_4
private theorem n5622_0_0j10 : SpanFeatureComponent (atomOwner ⟨5622,by decide⟩) 129 (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) (⟨4133,6400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5622_valid endpointValue5623_valid endpointPass5622_10
theorem atomReplay5622 : Numerics.SpanFeatureBounds (atomOwner ⟨5622,by decide⟩) (atomSpan ⟨5622,by decide⟩) (atomLeft ⟨5622,by decide⟩) (atomRight ⟨5622,by decide⟩) := by
  have hs : atomSpan ⟨5622,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5622,by decide⟩ = (⟨5850515981,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5622,by decide⟩ = (⟨4133,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5622_0_0j0
  · exact n5622_0_0j1
  · exact n5622_0_0j2
  · exact n5622_0_0j3
  · exact n5622_0_0j4
  · exact n5622_0_0j5
  · exact n5622_0_0j6
  · exact n5622_0_0j7
  · exact n5622_0_0j8
  · exact n5622_0_0j9
  · exact n5622_0_0j10
private theorem n5623_0_0j0 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t0
private theorem n5623_0_0j1 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t1
private theorem n5623_0_0j2 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t2
private theorem n5623_0_0j3 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t3
private theorem n5623_0_0j5 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t5
private theorem n5623_0_0j6 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5623_0_0v (fun _ => activeSpan129) n5623_0_0t6
private theorem n5623_0_0j7 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t7
private theorem n5623_0_0j8 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t8
private theorem n5623_0_0j9 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5623_0_0v (by simp) n5623_0_0t9
private theorem n5623_0_0j4 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5623_valid endpointValue5624_valid endpointPass5623_4
private theorem n5623_0_0j10 : SpanFeatureComponent (atomOwner ⟨5623,by decide⟩) 129 (⟨4133,6400,by decide,by decide⟩ : ℚ) (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5623_valid endpointValue5624_valid endpointPass5623_10
theorem atomReplay5623 : Numerics.SpanFeatureBounds (atomOwner ⟨5623,by decide⟩) (atomSpan ⟨5623,by decide⟩) (atomLeft ⟨5623,by decide⟩) (atomRight ⟨5623,by decide⟩) := by
  have hs : atomSpan ⟨5623,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5623,by decide⟩ = (⟨4133,6400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5623,by decide⟩ = (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5623_0_0j0
  · exact n5623_0_0j1
  · exact n5623_0_0j2
  · exact n5623_0_0j3
  · exact n5623_0_0j4
  · exact n5623_0_0j5
  · exact n5623_0_0j6
  · exact n5623_0_0j7
  · exact n5623_0_0j8
  · exact n5623_0_0j9
  · exact n5623_0_0j10
private theorem n5624_0_0j0 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t0
private theorem n5624_0_0j1 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t1
private theorem n5624_0_0j2 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t2
private theorem n5624_0_0j3 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t3
private theorem n5624_0_0j5 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t5
private theorem n5624_0_0j6 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5624_0_0v (fun _ => activeSpan129) n5624_0_0t6
private theorem n5624_0_0j7 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t7
private theorem n5624_0_0j8 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t8
private theorem n5624_0_0j9 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5624_0_0v (by simp) n5624_0_0t9
private theorem n5624_0_0j4 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5624_valid endpointValue5625_valid endpointPass5624_4
private theorem n5624_0_0j10 : SpanFeatureComponent (atomOwner ⟨5624,by decide⟩) 129 (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5624_valid endpointValue5625_valid endpointPass5624_10
theorem atomReplay5624 : Numerics.SpanFeatureBounds (atomOwner ⟨5624,by decide⟩) (atomSpan ⟨5624,by decide⟩) (atomLeft ⟨5624,by decide⟩) (atomRight ⟨5624,by decide⟩) := by
  have hs : atomSpan ⟨5624,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5624,by decide⟩ = (⟨5850648691,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5624,by decide⟩ = (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5624_0_0j0
  · exact n5624_0_0j1
  · exact n5624_0_0j2
  · exact n5624_0_0j3
  · exact n5624_0_0j4
  · exact n5624_0_0j5
  · exact n5624_0_0j6
  · exact n5624_0_0j7
  · exact n5624_0_0j8
  · exact n5624_0_0j9
  · exact n5624_0_0j10
private theorem n5625_0_0j0 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t0
private theorem n5625_0_0j1 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t1
private theorem n5625_0_0j2 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t2
private theorem n5625_0_0j3 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t3
private theorem n5625_0_0j5 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t5
private theorem n5625_0_0j6 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5625_0_0v (fun _ => activeSpan129) n5625_0_0t6
private theorem n5625_0_0j7 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t7
private theorem n5625_0_0j8 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t8
private theorem n5625_0_0j9 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5625_0_0v (by simp) n5625_0_0t9
private theorem n5625_0_0j4 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5625_valid endpointValue5626_valid endpointPass5625_4
private theorem n5625_0_0j10 : SpanFeatureComponent (atomOwner ⟨5625,by decide⟩) 129 (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5625_valid endpointValue5626_valid endpointPass5625_10
theorem atomReplay5625 : Numerics.SpanFeatureBounds (atomOwner ⟨5625,by decide⟩) (atomSpan ⟨5625,by decide⟩) (atomLeft ⟨5625,by decide⟩) (atomRight ⟨5625,by decide⟩) := by
  have hs : atomSpan ⟨5625,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5625,by decide⟩ = (⟨3656697119,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5625,by decide⟩ = (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5625_0_0j0
  · exact n5625_0_0j1
  · exact n5625_0_0j2
  · exact n5625_0_0j3
  · exact n5625_0_0j4
  · exact n5625_0_0j5
  · exact n5625_0_0j6
  · exact n5625_0_0j7
  · exact n5625_0_0j8
  · exact n5625_0_0j9
  · exact n5625_0_0j10
private theorem n5626_0_0j0 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t0
private theorem n5626_0_0j1 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t1
private theorem n5626_0_0j2 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t2
private theorem n5626_0_0j3 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t3
private theorem n5626_0_0j5 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t5
private theorem n5626_0_0j6 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5626_0_0v (fun _ => activeSpan129) n5626_0_0t6
private theorem n5626_0_0j7 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t7
private theorem n5626_0_0j8 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t8
private theorem n5626_0_0j9 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5626_0_0v (by simp) n5626_0_0t9
private theorem n5626_0_0j4 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5626_valid endpointValue5627_valid endpointPass5626_4
private theorem n5626_0_0j10 : SpanFeatureComponent (atomOwner ⟨5626,by decide⟩) 129 (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) (⟨91419523,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5626_valid endpointValue5627_valid endpointPass5626_10
theorem atomReplay5626 : Numerics.SpanFeatureBounds (atomOwner ⟨5626,by decide⟩) (atomSpan ⟨5626,by decide⟩) (atomLeft ⟨5626,by decide⟩) (atomRight ⟨5626,by decide⟩) := by
  have hs : atomSpan ⟨5626,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5626,by decide⟩ = (⟨1083478207,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5626,by decide⟩ = (⟨91419523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5626_0_0j0
  · exact n5626_0_0j1
  · exact n5626_0_0j2
  · exact n5626_0_0j3
  · exact n5626_0_0j4
  · exact n5626_0_0j5
  · exact n5626_0_0j6
  · exact n5626_0_0j7
  · exact n5626_0_0j8
  · exact n5626_0_0j9
  · exact n5626_0_0j10
private theorem n5627_0_0j0 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t0
private theorem n5627_0_0j1 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t1
private theorem n5627_0_0j2 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t2
private theorem n5627_0_0j3 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t3
private theorem n5627_0_0j5 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t5
private theorem n5627_0_0j6 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5627_0_0v (fun _ => activeSpan129) n5627_0_0t6
private theorem n5627_0_0j7 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t7
private theorem n5627_0_0j8 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t8
private theorem n5627_0_0j9 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5627_0_0v (by simp) n5627_0_0t9
private theorem n5627_0_0j4 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5627_valid endpointValue5628_valid endpointPass5627_4
private theorem n5627_0_0j10 : SpanFeatureComponent (atomOwner ⟨5627,by decide⟩) 129 (⟨91419523,141557760,by decide,by decide⟩ : ℚ) (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5627_valid endpointValue5628_valid endpointPass5627_10
theorem atomReplay5627 : Numerics.SpanFeatureBounds (atomOwner ⟨5627,by decide⟩) (atomSpan ⟨5627,by decide⟩) (atomLeft ⟨5627,by decide⟩) (atomRight ⟨5627,by decide⟩) := by
  have hs : atomSpan ⟨5627,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5627,by decide⟩ = (⟨91419523,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5627,by decide⟩ = (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5627_0_0j0
  · exact n5627_0_0j1
  · exact n5627_0_0j2
  · exact n5627_0_0j3
  · exact n5627_0_0j4
  · exact n5627_0_0j5
  · exact n5627_0_0j6
  · exact n5627_0_0j7
  · exact n5627_0_0j8
  · exact n5627_0_0j9
  · exact n5627_0_0j10
private theorem n5628_0_0j0 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t0
private theorem n5628_0_0j1 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t1
private theorem n5628_0_0j2 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t2
private theorem n5628_0_0j3 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t3
private theorem n5628_0_0j5 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t5
private theorem n5628_0_0j6 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5628_0_0v (fun _ => activeSpan129) n5628_0_0t6
private theorem n5628_0_0j7 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t7
private theorem n5628_0_0j8 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t8
private theorem n5628_0_0j9 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5628_0_0v (by simp) n5628_0_0t9
private theorem n5628_0_0j4 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5628_valid endpointValue5629_valid endpointPass5628_4
private theorem n5628_0_0j10 : SpanFeatureComponent (atomOwner ⟨5628,by decide⟩) 129 (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) (⟨27087891,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5628_valid endpointValue5629_valid endpointPass5628_10
theorem atomReplay5628 : Numerics.SpanFeatureBounds (atomOwner ⟨5628,by decide⟩) (atomSpan ⟨5628,by decide⟩) (atomLeft ⟨5628,by decide⟩) (atomRight ⟨5628,by decide⟩) := by
  have hs : atomSpan ⟨5628,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5628,by decide⟩ = (⟨29254584259,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5628,by decide⟩ = (⟨27087891,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5628_0_0j0
  · exact n5628_0_0j1
  · exact n5628_0_0j2
  · exact n5628_0_0j3
  · exact n5628_0_0j4
  · exact n5628_0_0j5
  · exact n5628_0_0j6
  · exact n5628_0_0j7
  · exact n5628_0_0j8
  · exact n5628_0_0j9
  · exact n5628_0_0j10
private theorem n5629_0_0j0 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t0
private theorem n5629_0_0j1 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t1
private theorem n5629_0_0j2 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t2
private theorem n5629_0_0j3 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t3
private theorem n5629_0_0j5 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t5
private theorem n5629_0_0j6 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5629_0_0v (fun _ => activeSpan129) n5629_0_0t6
private theorem n5629_0_0j7 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t7
private theorem n5629_0_0j8 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t8
private theorem n5629_0_0j9 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5629_0_0v (by simp) n5629_0_0t9
private theorem n5629_0_0j4 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5629_valid endpointValue5630_valid endpointPass5629_4
private theorem n5629_0_0j10 : SpanFeatureComponent (atomOwner ⟨5629,by decide⟩) 129 (⟨27087891,41943040,by decide,by decide⟩ : ℚ) (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5629_valid endpointValue5630_valid endpointPass5629_10
theorem atomReplay5629 : Numerics.SpanFeatureBounds (atomOwner ⟨5629,by decide⟩) (atomSpan ⟨5629,by decide⟩) (atomLeft ⟨5629,by decide⟩) (atomRight ⟨5629,by decide⟩) := by
  have hs : atomSpan ⟨5629,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5629,by decide⟩ = (⟨27087891,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5629,by decide⟩ = (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5629_0_0j0
  · exact n5629_0_0j1
  · exact n5629_0_0j2
  · exact n5629_0_0j3
  · exact n5629_0_0j4
  · exact n5629_0_0j5
  · exact n5629_0_0j6
  · exact n5629_0_0j7
  · exact n5629_0_0j8
  · exact n5629_0_0j9
  · exact n5629_0_0j10
private theorem n5630_0_0j0 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t0
private theorem n5630_0_0j1 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t1
private theorem n5630_0_0j2 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t2
private theorem n5630_0_0j3 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t3
private theorem n5630_0_0j5 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t5
private theorem n5630_0_0j6 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5630_0_0v (fun _ => activeSpan129) n5630_0_0t6
private theorem n5630_0_0j7 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t7
private theorem n5630_0_0j8 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t8
private theorem n5630_0_0j9 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5630_0_0v (by simp) n5630_0_0t9
private theorem n5630_0_0j4 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5630_valid endpointValue5631_valid endpointPass5630_4
private theorem n5630_0_0j10 : SpanFeatureComponent (atomOwner ⟨5630,by decide⟩) 129 (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) (⟨57139847,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5630_valid endpointValue5631_valid endpointPass5630_10
theorem atomReplay5630 : Numerics.SpanFeatureBounds (atomOwner ⟨5630,by decide⟩) (atomSpan ⟨5630,by decide⟩) (atomLeft ⟨5630,by decide⟩) (atomRight ⟨5630,by decide⟩) := by
  have hs : atomSpan ⟨5630,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5630,by decide⟩ = (⟨29255261417,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5630,by decide⟩ = (⟨57139847,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5630_0_0j0
  · exact n5630_0_0j1
  · exact n5630_0_0j2
  · exact n5630_0_0j3
  · exact n5630_0_0j4
  · exact n5630_0_0j5
  · exact n5630_0_0j6
  · exact n5630_0_0j7
  · exact n5630_0_0j8
  · exact n5630_0_0j9
  · exact n5630_0_0j10
private theorem n5631_0_0j0 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t0
private theorem n5631_0_0j1 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t1
private theorem n5631_0_0j2 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t2
private theorem n5631_0_0j3 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t3
private theorem n5631_0_0j5 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t5
private theorem n5631_0_0j6 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n5631_0_0v (fun _ => activeSpan129) n5631_0_0t6
private theorem n5631_0_0j7 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t7
private theorem n5631_0_0j8 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t8
private theorem n5631_0_0j9 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n5631_0_0v (by simp) n5631_0_0t9
private theorem n5631_0_0j4 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue5631_valid endpointValue5632_valid endpointPass5631_4
private theorem n5631_0_0j10 : SpanFeatureComponent (atomOwner ⟨5631,by decide⟩) 129 (⟨57139847,88473600,by decide,by decide⟩ : ℚ) (⟨216710689,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue5631_valid endpointValue5632_valid endpointPass5631_10
theorem atomReplay5631 : Numerics.SpanFeatureBounds (atomOwner ⟨5631,by decide⟩) (atomSpan ⟨5631,by decide⟩) (atomLeft ⟨5631,by decide⟩) (atomRight ⟨5631,by decide⟩) := by
  have hs : atomSpan ⟨5631,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨5631,by decide⟩ = (⟨57139847,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨5631,by decide⟩ = (⟨216710689,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n5631_0_0j0
  · exact n5631_0_0j1
  · exact n5631_0_0j2
  · exact n5631_0_0j3
  · exact n5631_0_0j4
  · exact n5631_0_0j5
  · exact n5631_0_0j6
  · exact n5631_0_0j7
  · exact n5631_0_0j8
  · exact n5631_0_0j9
  · exact n5631_0_0j10

theorem replayPart175 : CoversIndices AtomReplayed 5600 5632 := by
  refine coversIndices_of_fin (P := AtomReplayed) 5600 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay5600
  · intro h
    exact atomReplay5601
  · intro h
    exact atomReplay5602
  · intro h
    exact atomReplay5603
  · intro h
    exact atomReplay5604
  · intro h
    exact atomReplay5605
  · intro h
    exact atomReplay5606
  · intro h
    exact atomReplay5607
  · intro h
    exact atomReplay5608
  · intro h
    exact atomReplay5609
  · intro h
    exact atomReplay5610
  · intro h
    exact atomReplay5611
  · intro h
    exact atomReplay5612
  · intro h
    exact atomReplay5613
  · intro h
    exact atomReplay5614
  · intro h
    exact atomReplay5615
  · intro h
    exact atomReplay5616
  · intro h
    exact atomReplay5617
  · intro h
    exact atomReplay5618
  · intro h
    exact atomReplay5619
  · intro h
    exact atomReplay5620
  · intro h
    exact atomReplay5621
  · intro h
    exact atomReplay5622
  · intro h
    exact atomReplay5623
  · intro h
    exact atomReplay5624
  · intro h
    exact atomReplay5625
  · intro h
    exact atomReplay5626
  · intro h
    exact atomReplay5627
  · intro h
    exact atomReplay5628
  · intro h
    exact atomReplay5629
  · intro h
    exact atomReplay5630
  · intro h
    exact atomReplay5631
end Frankl.CertificateFeature
