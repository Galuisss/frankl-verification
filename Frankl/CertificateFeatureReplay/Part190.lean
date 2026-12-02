import Frankl.CertificateFeatureReplayBase
import Frankl.CertificateFeatureChecks.Part190
import Frankl.CertificateFeatureReplay.Part188
import Frankl.CertificateActiveSets.Part032
import Frankl.FeatureResidualReplay
import Frankl.CertificateEndpointChecks
import Frankl.CertificateDerivativeRegions.Part017
import Frankl.CertificateDerivativeRegions.Part048
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Frankl.CertificateFeature
open Frankl.Numerics Frankl.Numerics.Box
private theorem n6080_0_0j0 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t0
private theorem n6080_0_0j1 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t1
private theorem n6080_0_0j2 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t2
private theorem n6080_0_0j3 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t3
private theorem n6080_0_0j5 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t5
private theorem n6080_0_0j6 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6080_0_0v (fun _ => activeSpan129) n6080_0_0t6
private theorem n6080_0_0j7 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t7
private theorem n6080_0_0j8 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t8
private theorem n6080_0_0j9 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6080_0_0v (by simp) n6080_0_0t9
private theorem n6080_0_0j4 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6080_valid endpointValue6081_valid endpointPass6080_4
private theorem n6080_0_0j10 : SpanFeatureComponent (atomOwner ⟨6080,by decide⟩) 129 (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6080_valid endpointValue6081_valid endpointPass6080_10
theorem atomReplay6080 : Numerics.SpanFeatureBounds (atomOwner ⟨6080,by decide⟩) (atomSpan ⟨6080,by decide⟩) (atomLeft ⟨6080,by decide⟩) (atomRight ⟨6080,by decide⟩) := by
  have hs : atomSpan ⟨6080,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6080,by decide⟩ = (⟨29429385767,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6080,by decide⟩ = (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6080_0_0j0
  · exact n6080_0_0j1
  · exact n6080_0_0j2
  · exact n6080_0_0j3
  · exact n6080_0_0j4
  · exact n6080_0_0j5
  · exact n6080_0_0j6
  · exact n6080_0_0j7
  · exact n6080_0_0j8
  · exact n6080_0_0j9
  · exact n6080_0_0j10
private theorem n6081_0_0j0 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t0
private theorem n6081_0_0j1 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t1
private theorem n6081_0_0j2 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t2
private theorem n6081_0_0j3 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t3
private theorem n6081_0_0j5 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t5
private theorem n6081_0_0j6 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6081_0_0v (fun _ => activeSpan129) n6081_0_0t6
private theorem n6081_0_0j7 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t7
private theorem n6081_0_0j8 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t8
private theorem n6081_0_0j9 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6081_0_0v (by simp) n6081_0_0t9
private theorem n6081_0_0j4 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6081_valid endpointValue6082_valid endpointPass6081_4
private theorem n6081_0_0j10 : SpanFeatureComponent (atomOwner ⟨6081,by decide⟩) 129 (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) (⟨217998859,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6081_valid endpointValue6082_valid endpointPass6081_10
theorem atomReplay6081 : Numerics.SpanFeatureBounds (atomOwner ⟨6081,by decide⟩) (atomSpan ⟨6081,by decide⟩) (atomLeft ⟨6081,by decide⟩) (atomRight ⟨6081,by decide⟩) := by
  have hs : atomSpan ⟨6081,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6081,by decide⟩ = (⟨3678702083,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6081,by decide⟩ = (⟨217998859,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6081_0_0j0
  · exact n6081_0_0j1
  · exact n6081_0_0j2
  · exact n6081_0_0j3
  · exact n6081_0_0j4
  · exact n6081_0_0j5
  · exact n6081_0_0j6
  · exact n6081_0_0j7
  · exact n6081_0_0j8
  · exact n6081_0_0j9
  · exact n6081_0_0j10
private theorem n6082_0_0j0 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t0
private theorem n6082_0_0j1 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t1
private theorem n6082_0_0j2 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t2
private theorem n6082_0_0j3 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t3
private theorem n6082_0_0j5 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t5
private theorem n6082_0_0j6 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6082_0_0v (fun _ => activeSpan129) n6082_0_0t6
private theorem n6082_0_0j7 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t7
private theorem n6082_0_0j8 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t8
private theorem n6082_0_0j9 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6082_0_0v (by simp) n6082_0_0t9
private theorem n6082_0_0j4 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6082_valid endpointValue6083_valid endpointPass6082_4
private theorem n6082_0_0j10 : SpanFeatureComponent (atomOwner ⟨6082,by decide⟩) 129 (⟨217998859,335544320,by decide,by decide⟩ : ℚ) (⟨459844901,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6082_valid endpointValue6083_valid endpointPass6082_10
theorem atomReplay6082 : Numerics.SpanFeatureBounds (atomOwner ⟨6082,by decide⟩) (atomSpan ⟨6082,by decide⟩) (atomLeft ⟨6082,by decide⟩) (atomRight ⟨6082,by decide⟩) := by
  have hs : atomSpan ⟨6082,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6082,by decide⟩ = (⟨217998859,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6082,by decide⟩ = (⟨459844901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6082_0_0j0
  · exact n6082_0_0j1
  · exact n6082_0_0j2
  · exact n6082_0_0j3
  · exact n6082_0_0j4
  · exact n6082_0_0j5
  · exact n6082_0_0j6
  · exact n6082_0_0j7
  · exact n6082_0_0j8
  · exact n6082_0_0j9
  · exact n6082_0_0j10
private theorem n6083_0_0j0 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t0
private theorem n6083_0_0j1 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t1
private theorem n6083_0_0j2 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t2
private theorem n6083_0_0j3 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t3
private theorem n6083_0_0j5 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t5
private theorem n6083_0_0j6 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6083_0_0v (fun _ => activeSpan129) n6083_0_0t6
private theorem n6083_0_0j7 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t7
private theorem n6083_0_0j8 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t8
private theorem n6083_0_0j9 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6083_0_0v (by simp) n6083_0_0t9
private theorem n6083_0_0j4 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6083_valid endpointValue6084_valid endpointPass6083_4
private theorem n6083_0_0j10 : SpanFeatureComponent (atomOwner ⟨6083,by decide⟩) 129 (⟨459844901,707788800,by decide,by decide⟩ : ℚ) (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6083_valid endpointValue6084_valid endpointPass6083_10
theorem atomReplay6083 : Numerics.SpanFeatureBounds (atomOwner ⟨6083,by decide⟩) (atomSpan ⟨6083,by decide⟩) (atomLeft ⟨6083,by decide⟩) (atomRight ⟨6083,by decide⟩) := by
  have hs : atomSpan ⟨6083,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6083,by decide⟩ = (⟨459844901,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6083,by decide⟩ = (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6083_0_0j0
  · exact n6083_0_0j1
  · exact n6083_0_0j2
  · exact n6083_0_0j3
  · exact n6083_0_0j4
  · exact n6083_0_0j5
  · exact n6083_0_0j6
  · exact n6083_0_0j7
  · exact n6083_0_0j8
  · exact n6083_0_0j9
  · exact n6083_0_0j10
private theorem n6084_0_0j0 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t0
private theorem n6084_0_0j1 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t1
private theorem n6084_0_0j2 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t2
private theorem n6084_0_0j3 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t3
private theorem n6084_0_0j5 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t5
private theorem n6084_0_0j6 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6084_0_0v (fun _ => activeSpan129) n6084_0_0t6
private theorem n6084_0_0j7 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t7
private theorem n6084_0_0j8 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t8
private theorem n6084_0_0j9 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6084_0_0v (by simp) n6084_0_0t9
private theorem n6084_0_0j4 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6084_valid endpointValue6085_valid endpointPass6084_4
private theorem n6084_0_0j10 : SpanFeatureComponent (atomOwner ⟨6084,by decide⟩) 129 (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) (⟨136252427,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6084_valid endpointValue6085_valid endpointPass6084_10
theorem atomReplay6084 : Numerics.SpanFeatureBounds (atomOwner ⟨6084,by decide⟩) (atomSpan ⟨6084,by decide⟩) (atomLeft ⟨6084,by decide⟩) (atomRight ⟨6084,by decide⟩) := by
  have hs : atomSpan ⟨6084,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6084,by decide⟩ = (⟨5886059951,9059696640,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6084,by decide⟩ = (⟨136252427,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6084_0_0j0
  · exact n6084_0_0j1
  · exact n6084_0_0j2
  · exact n6084_0_0j3
  · exact n6084_0_0j4
  · exact n6084_0_0j5
  · exact n6084_0_0j6
  · exact n6084_0_0j7
  · exact n6084_0_0j8
  · exact n6084_0_0j9
  · exact n6084_0_0j10
private theorem n6085_0_0j0 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t0
private theorem n6085_0_0j1 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t1
private theorem n6085_0_0j2 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t2
private theorem n6085_0_0j3 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t3
private theorem n6085_0_0j5 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t5
private theorem n6085_0_0j6 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6085_0_0v (fun _ => activeSpan129) n6085_0_0t6
private theorem n6085_0_0j7 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t7
private theorem n6085_0_0j8 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t8
private theorem n6085_0_0j9 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6085_0_0v (by simp) n6085_0_0t9
private theorem n6085_0_0j4 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6085_valid endpointValue6086_valid endpointPass6085_4
private theorem n6085_0_0j10 : SpanFeatureComponent (atomOwner ⟨6085,by decide⟩) 129 (⟨136252427,209715200,by decide,by decide⟩ : ℚ) (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6085_valid endpointValue6086_valid endpointPass6085_10
theorem atomReplay6085 : Numerics.SpanFeatureBounds (atomOwner ⟨6085,by decide⟩) (atomSpan ⟨6085,by decide⟩) (atomLeft ⟨6085,by decide⟩) (atomRight ⟨6085,by decide⟩) := by
  have hs : atomSpan ⟨6085,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6085,by decide⟩ = (⟨136252427,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6085,by decide⟩ = (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6085_0_0j0
  · exact n6085_0_0j1
  · exact n6085_0_0j2
  · exact n6085_0_0j3
  · exact n6085_0_0j4
  · exact n6085_0_0j5
  · exact n6085_0_0j6
  · exact n6085_0_0j7
  · exact n6085_0_0j8
  · exact n6085_0_0j9
  · exact n6085_0_0j10
private theorem n6086_0_0j0 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t0
private theorem n6086_0_0j1 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t1
private theorem n6086_0_0j2 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t2
private theorem n6086_0_0j3 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t3
private theorem n6086_0_0j5 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t5
private theorem n6086_0_0j6 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6086_0_0v (fun _ => activeSpan129) n6086_0_0t6
private theorem n6086_0_0j7 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t7
private theorem n6086_0_0j8 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t8
private theorem n6086_0_0j9 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6086_0_0v (by simp) n6086_0_0t9
private theorem n6086_0_0j4 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6086_valid endpointValue6087_valid endpointPass6086_4
private theorem n6086_0_0j10 : SpanFeatureComponent (atomOwner ⟨6086,by decide⟩) 129 (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) (⟨1437059,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6086_valid endpointValue6087_valid endpointPass6086_10
theorem atomReplay6086 : Numerics.SpanFeatureBounds (atomOwner ⟨6086,by decide⟩) (atomSpan ⟨6086,by decide⟩) (atomLeft ⟨6086,by decide⟩) (atomRight ⟨6086,by decide⟩) := by
  have hs : atomSpan ⟨6086,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6086,by decide⟩ = (⟨29430747089,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6086,by decide⟩ = (⟨1437059,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6086_0_0j0
  · exact n6086_0_0j1
  · exact n6086_0_0j2
  · exact n6086_0_0j3
  · exact n6086_0_0j4
  · exact n6086_0_0j5
  · exact n6086_0_0j6
  · exact n6086_0_0j7
  · exact n6086_0_0j8
  · exact n6086_0_0j9
  · exact n6086_0_0j10
private theorem n6087_0_0j0 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t0
private theorem n6087_0_0j1 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t1
private theorem n6087_0_0j2 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t2
private theorem n6087_0_0j3 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t3
private theorem n6087_0_0j5 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t5
private theorem n6087_0_0j6 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6087_0_0v (fun _ => activeSpan129) n6087_0_0t6
private theorem n6087_0_0j7 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t7
private theorem n6087_0_0j8 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t8
private theorem n6087_0_0j9 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6087_0_0v (by simp) n6087_0_0t9
private theorem n6087_0_0j4 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6087_valid endpointValue6088_valid endpointPass6087_4
private theorem n6087_0_0j10 : SpanFeatureComponent (atomOwner ⟨6087,by decide⟩) 129 (⟨1437059,2211840,by decide,by decide⟩ : ℚ) (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6087_valid endpointValue6088_valid endpointPass6087_10
theorem atomReplay6087 : Numerics.SpanFeatureBounds (atomOwner ⟨6087,by decide⟩) (atomSpan ⟨6087,by decide⟩) (atomLeft ⟨6087,by decide⟩) (atomRight ⟨6087,by decide⟩) := by
  have hs : atomSpan ⟨6087,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6087,by decide⟩ = (⟨1437059,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6087,by decide⟩ = (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6087_0_0j0
  · exact n6087_0_0j1
  · exact n6087_0_0j2
  · exact n6087_0_0j3
  · exact n6087_0_0j4
  · exact n6087_0_0j5
  · exact n6087_0_0j6
  · exact n6087_0_0j7
  · exact n6087_0_0j8
  · exact n6087_0_0j9
  · exact n6087_0_0j10
private theorem n6088_0_0j0 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t0
private theorem n6088_0_0j1 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t1
private theorem n6088_0_0j2 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t2
private theorem n6088_0_0j3 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t3
private theorem n6088_0_0j5 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t5
private theorem n6088_0_0j6 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6088_0_0v (fun _ => activeSpan129) n6088_0_0t6
private theorem n6088_0_0j7 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t7
private theorem n6088_0_0j8 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t8
private theorem n6088_0_0j9 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6088_0_0v (by simp) n6088_0_0t9
private theorem n6088_0_0j4 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6088_valid endpointValue6089_valid endpointPass6088_4
private theorem n6088_0_0j10 : SpanFeatureComponent (atomOwner ⟨6088,by decide⟩) 129 (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6088_valid endpointValue6089_valid endpointPass6088_10
theorem atomReplay6088 : Numerics.SpanFeatureBounds (atomOwner ⟨6088,by decide⟩) (atomSpan ⟨6088,by decide⟩) (atomLeft ⟨6088,by decide⟩) (atomRight ⟨6088,by decide⟩) := by
  have hs : atomSpan ⟨6088,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6088,by decide⟩ = (⟨1090043997,1677721600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6088,by decide⟩ = (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6088_0_0j0
  · exact n6088_0_0j1
  · exact n6088_0_0j2
  · exact n6088_0_0j3
  · exact n6088_0_0j4
  · exact n6088_0_0j5
  · exact n6088_0_0j6
  · exact n6088_0_0j7
  · exact n6088_0_0j8
  · exact n6088_0_0j9
  · exact n6088_0_0j10
private theorem n6089_0_0j0 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t0
private theorem n6089_0_0j1 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t1
private theorem n6089_0_0j2 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t2
private theorem n6089_0_0j3 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t3
private theorem n6089_0_0j5 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t5
private theorem n6089_0_0j6 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6089_0_0v (fun _ => activeSpan129) n6089_0_0t6
private theorem n6089_0_0j7 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t7
private theorem n6089_0_0j8 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t8
private theorem n6089_0_0j9 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6089_0_0v (by simp) n6089_0_0t9
private theorem n6089_0_0j4 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6089_valid endpointValue6090_valid endpointPass6089_4
private theorem n6089_0_0j10 : SpanFeatureComponent (atomOwner ⟨6089,by decide⟩) 129 (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6089_valid endpointValue6090_valid endpointPass6089_10
theorem atomReplay6089 : Numerics.SpanFeatureBounds (atomOwner ⟨6089,by decide⟩) (atomSpan ⟨6089,by decide⟩) (atomLeft ⟨6089,by decide⟩) (atomRight ⟨6089,by decide⟩) := by
  have hs : atomSpan ⟨6089,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6089,by decide⟩ = (⟨735785147,1132462080,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6089,by decide⟩ = (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6089_0_0j0
  · exact n6089_0_0j1
  · exact n6089_0_0j2
  · exact n6089_0_0j3
  · exact n6089_0_0j4
  · exact n6089_0_0j5
  · exact n6089_0_0j6
  · exact n6089_0_0j7
  · exact n6089_0_0j8
  · exact n6089_0_0j9
  · exact n6089_0_0j10
private theorem n6090_0_0j0 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t0
private theorem n6090_0_0j1 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t1
private theorem n6090_0_0j2 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t2
private theorem n6090_0_0j3 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t3
private theorem n6090_0_0j5 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t5
private theorem n6090_0_0j6 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6090_0_0v (fun _ => activeSpan129) n6090_0_0t6
private theorem n6090_0_0j7 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t7
private theorem n6090_0_0j8 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t8
private theorem n6090_0_0j9 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6090_0_0v (by simp) n6090_0_0t9
private theorem n6090_0_0j4 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6090_valid endpointValue6091_valid endpointPass6090_4
private theorem n6090_0_0j10 : SpanFeatureComponent (atomOwner ⟨6090,by decide⟩) 129 (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) (⟨17032313,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6090_valid endpointValue6091_valid endpointPass6090_10
theorem atomReplay6090 : Numerics.SpanFeatureBounds (atomOwner ⟨6090,by decide⟩) (atomSpan ⟨6090,by decide⟩) (atomLeft ⟨6090,by decide⟩) (atomRight ⟨6090,by decide⟩) := by
  have hs : atomSpan ⟨6090,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6090,by decide⟩ = (⟨29431622197,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6090,by decide⟩ = (⟨17032313,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6090_0_0j0
  · exact n6090_0_0j1
  · exact n6090_0_0j2
  · exact n6090_0_0j3
  · exact n6090_0_0j4
  · exact n6090_0_0j5
  · exact n6090_0_0j6
  · exact n6090_0_0j7
  · exact n6090_0_0j8
  · exact n6090_0_0j9
  · exact n6090_0_0j10
private theorem n6091_0_0j0 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t0
private theorem n6091_0_0j1 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t1
private theorem n6091_0_0j2 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t2
private theorem n6091_0_0j3 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t3
private theorem n6091_0_0j5 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t5
private theorem n6091_0_0j6 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6091_0_0v (fun _ => activeSpan129) n6091_0_0t6
private theorem n6091_0_0j7 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t7
private theorem n6091_0_0j8 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t8
private theorem n6091_0_0j9 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6091_0_0v (by simp) n6091_0_0t9
private theorem n6091_0_0j4 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6091_valid endpointValue6092_valid endpointPass6091_4
private theorem n6091_0_0j10 : SpanFeatureComponent (atomOwner ⟨6091,by decide⟩) 129 (⟨17032313,26214400,by decide,by decide⟩ : ℚ) (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6091_valid endpointValue6092_valid endpointPass6091_10
theorem atomReplay6091 : Numerics.SpanFeatureBounds (atomOwner ⟨6091,by decide⟩) (atomSpan ⟨6091,by decide⟩) (atomLeft ⟨6091,by decide⟩) (atomRight ⟨6091,by decide⟩) := by
  have hs : atomSpan ⟨6091,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6091,by decide⟩ = (⟨17032313,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6091,by decide⟩ = (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6091_0_0j0
  · exact n6091_0_0j1
  · exact n6091_0_0j2
  · exact n6091_0_0j3
  · exact n6091_0_0j4
  · exact n6091_0_0j5
  · exact n6091_0_0j6
  · exact n6091_0_0j7
  · exact n6091_0_0j8
  · exact n6091_0_0j9
  · exact n6091_0_0j10
private theorem n6092_0_0j0 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t0
private theorem n6092_0_0j1 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t1
private theorem n6092_0_0j2 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t2
private theorem n6092_0_0j3 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t3
private theorem n6092_0_0j5 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t5
private theorem n6092_0_0j6 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6092_0_0v (fun _ => activeSpan129) n6092_0_0t6
private theorem n6092_0_0j7 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t7
private theorem n6092_0_0j8 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t8
private theorem n6092_0_0j9 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6092_0_0v (by simp) n6092_0_0t9
private theorem n6092_0_0j4 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6092_valid endpointValue6093_valid endpointPass6092_4
private theorem n6092_0_0j10 : SpanFeatureComponent (atomOwner ⟨6092,by decide⟩) 129 (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6092_valid endpointValue6093_valid endpointPass6092_10
theorem atomReplay6092 : Numerics.SpanFeatureBounds (atomOwner ⟨6092,by decide⟩) (atomSpan ⟨6092,by decide⟩) (atomLeft ⟨6092,by decide⟩) (atomRight ⟨6092,by decide⟩) := by
  have hs : atomSpan ⟨6092,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6092,by decide⟩ = (⟨1177281995,1811939328,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6092,by decide⟩ = (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6092_0_0j0
  · exact n6092_0_0j1
  · exact n6092_0_0j2
  · exact n6092_0_0j3
  · exact n6092_0_0j4
  · exact n6092_0_0j5
  · exact n6092_0_0j6
  · exact n6092_0_0j7
  · exact n6092_0_0j8
  · exact n6092_0_0j9
  · exact n6092_0_0j10
private theorem n6093_0_0j0 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t0
private theorem n6093_0_0j1 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t1
private theorem n6093_0_0j2 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t2
private theorem n6093_0_0j3 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t3
private theorem n6093_0_0j5 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t5
private theorem n6093_0_0j6 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6093_0_0v (fun _ => activeSpan129) n6093_0_0t6
private theorem n6093_0_0j7 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t7
private theorem n6093_0_0j8 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t8
private theorem n6093_0_0j9 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6093_0_0v (by simp) n6093_0_0t9
private theorem n6093_0_0j4 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6093_valid endpointValue6094_valid endpointPass6093_4
private theorem n6093_0_0j10 : SpanFeatureComponent (atomOwner ⟨6093,by decide⟩) 129 (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) (⟨218018303,335544320,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6093_valid endpointValue6094_valid endpointPass6093_10
theorem atomReplay6093 : Numerics.SpanFeatureBounds (atomOwner ⟨6093,by decide⟩) (atomSpan ⟨6093,by decide⟩) (atomLeft ⟨6093,by decide⟩) (atomRight ⟨6093,by decide⟩) := by
  have hs : atomSpan ⟨6093,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6093,by decide⟩ = (⟨3679032653,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6093,by decide⟩ = (⟨218018303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6093_0_0j0
  · exact n6093_0_0j1
  · exact n6093_0_0j2
  · exact n6093_0_0j3
  · exact n6093_0_0j4
  · exact n6093_0_0j5
  · exact n6093_0_0j6
  · exact n6093_0_0j7
  · exact n6093_0_0j8
  · exact n6093_0_0j9
  · exact n6093_0_0j10
private theorem n6094_0_0j0 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t0
private theorem n6094_0_0j1 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t1
private theorem n6094_0_0j2 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t2
private theorem n6094_0_0j3 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t3
private theorem n6094_0_0j5 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t5
private theorem n6094_0_0j6 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6094_0_0v (fun _ => activeSpan129) n6094_0_0t6
private theorem n6094_0_0j7 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t7
private theorem n6094_0_0j8 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t8
private theorem n6094_0_0j9 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6094_0_0v (by simp) n6094_0_0t9
private theorem n6094_0_0j4 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6094_valid endpointValue6095_valid endpointPass6094_4
private theorem n6094_0_0j10 : SpanFeatureComponent (atomOwner ⟨6094,by decide⟩) 129 (⟨218018303,335544320,by decide,by decide⟩ : ℚ) (⟨57485701,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6094_valid endpointValue6095_valid endpointPass6094_10
theorem atomReplay6094 : Numerics.SpanFeatureBounds (atomOwner ⟨6094,by decide⟩) (atomSpan ⟨6094,by decide⟩) (atomLeft ⟨6094,by decide⟩) (atomRight ⟨6094,by decide⟩) := by
  have hs : atomSpan ⟨6094,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6094,by decide⟩ = (⟨218018303,335544320,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6094,by decide⟩ = (⟨57485701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6094_0_0j0
  · exact n6094_0_0j1
  · exact n6094_0_0j2
  · exact n6094_0_0j3
  · exact n6094_0_0j4
  · exact n6094_0_0j5
  · exact n6094_0_0j6
  · exact n6094_0_0j7
  · exact n6094_0_0j8
  · exact n6094_0_0j9
  · exact n6094_0_0j10
private theorem n6095_0_0j0 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t0
private theorem n6095_0_0j1 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t1
private theorem n6095_0_0j2 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t2
private theorem n6095_0_0j3 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t3
private theorem n6095_0_0j5 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t5
private theorem n6095_0_0j6 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6095_0_0v (fun _ => activeSpan129) n6095_0_0t6
private theorem n6095_0_0j7 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t7
private theorem n6095_0_0j8 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t8
private theorem n6095_0_0j9 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6095_0_0v (by simp) n6095_0_0t9
private theorem n6095_0_0j4 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6095_valid endpointValue6096_valid endpointPass6095_4
private theorem n6095_0_0j10 : SpanFeatureComponent (atomOwner ⟨6095,by decide⟩) 129 (⟨57485701,88473600,by decide,by decide⟩ : ℚ) (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6095_valid endpointValue6096_valid endpointPass6095_10
theorem atomReplay6095 : Numerics.SpanFeatureBounds (atomOwner ⟨6095,by decide⟩) (atomSpan ⟨6095,by decide⟩) (atomLeft ⟨6095,by decide⟩) (atomRight ⟨6095,by decide⟩) := by
  have hs : atomSpan ⟨6095,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6095,by decide⟩ = (⟨57485701,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6095,by decide⟩ = (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6095_0_0j0
  · exact n6095_0_0j1
  · exact n6095_0_0j2
  · exact n6095_0_0j3
  · exact n6095_0_0j4
  · exact n6095_0_0j5
  · exact n6095_0_0j6
  · exact n6095_0_0j7
  · exact n6095_0_0j8
  · exact n6095_0_0j9
  · exact n6095_0_0j10
private theorem n6096_0_0j0 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t0
private theorem n6096_0_0j1 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t1
private theorem n6096_0_0j2 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t2
private theorem n6096_0_0j3 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t3
private theorem n6096_0_0j5 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t5
private theorem n6096_0_0j6 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6096_0_0v (fun _ => activeSpan129) n6096_0_0t6
private theorem n6096_0_0j7 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t7
private theorem n6096_0_0j8 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t8
private theorem n6096_0_0j9 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6096_0_0v (by simp) n6096_0_0t9
private theorem n6096_0_0j4 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6096_valid endpointValue6097_valid endpointPass6096_4
private theorem n6096_0_0j10 : SpanFeatureComponent (atomOwner ⟨6096,by decide⟩) 129 (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) (⟨27252861,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6096_valid endpointValue6097_valid endpointPass6096_10
theorem atomReplay6096 : Numerics.SpanFeatureBounds (atomOwner ⟨6096,by decide⟩) (atomSpan ⟨6096,by decide⟩) (atomLeft ⟨6096,by decide⟩) (atomRight ⟨6096,by decide⟩) := by
  have hs : atomSpan ⟨6096,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6096,by decide⟩ = (⟨29432885239,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6096,by decide⟩ = (⟨27252861,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6096_0_0j0
  · exact n6096_0_0j1
  · exact n6096_0_0j2
  · exact n6096_0_0j3
  · exact n6096_0_0j4
  · exact n6096_0_0j5
  · exact n6096_0_0j6
  · exact n6096_0_0j7
  · exact n6096_0_0j8
  · exact n6096_0_0j9
  · exact n6096_0_0j10
private theorem n6097_0_0j0 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t0
private theorem n6097_0_0j1 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t1
private theorem n6097_0_0j2 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t2
private theorem n6097_0_0j3 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t3
private theorem n6097_0_0j5 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t5
private theorem n6097_0_0j6 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6097_0_0v (fun _ => activeSpan129) n6097_0_0t6
private theorem n6097_0_0j7 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t7
private theorem n6097_0_0j8 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t8
private theorem n6097_0_0j9 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6097_0_0v (by simp) n6097_0_0t9
private theorem n6097_0_0j4 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6097_valid endpointValue6098_valid endpointPass6097_4
private theorem n6097_0_0j10 : SpanFeatureComponent (atomOwner ⟨6097,by decide⟩) 129 (⟨27252861,41943040,by decide,by decide⟩ : ℚ) (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6097_valid endpointValue6098_valid endpointPass6097_10
theorem atomReplay6097 : Numerics.SpanFeatureBounds (atomOwner ⟨6097,by decide⟩) (atomSpan ⟨6097,by decide⟩) (atomLeft ⟨6097,by decide⟩) (atomRight ⟨6097,by decide⟩) := by
  have hs : atomSpan ⟨6097,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6097,by decide⟩ = (⟨27252861,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6097,by decide⟩ = (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6097_0_0j0
  · exact n6097_0_0j1
  · exact n6097_0_0j2
  · exact n6097_0_0j3
  · exact n6097_0_0j4
  · exact n6097_0_0j5
  · exact n6097_0_0j6
  · exact n6097_0_0j7
  · exact n6097_0_0j8
  · exact n6097_0_0j9
  · exact n6097_0_0j10
private theorem n6098_0_0j0 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t0
private theorem n6098_0_0j1 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t1
private theorem n6098_0_0j2 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t2
private theorem n6098_0_0j3 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t3
private theorem n6098_0_0j5 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t5
private theorem n6098_0_0j6 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6098_0_0v (fun _ => activeSpan129) n6098_0_0t6
private theorem n6098_0_0j7 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t7
private theorem n6098_0_0j8 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t8
private theorem n6098_0_0j9 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6098_0_0v (by simp) n6098_0_0t9
private theorem n6098_0_0j4 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6098_valid endpointValue6099_valid endpointPass6098_4
private theorem n6098_0_0j10 : SpanFeatureComponent (atomOwner ⟨6098,by decide⟩) 129 (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) (⟨91979669,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6098_valid endpointValue6099_valid endpointPass6098_10
theorem atomReplay6098 : Numerics.SpanFeatureBounds (atomOwner ⟨6098,by decide⟩) (atomSpan ⟨6098,by decide⟩) (atomLeft ⟨6098,by decide⟩) (atomRight ⟨6098,by decide⟩) := by
  have hs : atomSpan ⟨6098,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6098,by decide⟩ = (⟨29433292829,45298483200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6098,by decide⟩ = (⟨91979669,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6098_0_0j0
  · exact n6098_0_0j1
  · exact n6098_0_0j2
  · exact n6098_0_0j3
  · exact n6098_0_0j4
  · exact n6098_0_0j5
  · exact n6098_0_0j6
  · exact n6098_0_0j7
  · exact n6098_0_0j8
  · exact n6098_0_0j9
  · exact n6098_0_0j10
private theorem n6099_0_0j0 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t0
private theorem n6099_0_0j1 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t1
private theorem n6099_0_0j2 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t2
private theorem n6099_0_0j3 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t3
private theorem n6099_0_0j5 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t5
private theorem n6099_0_0j6 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6099_0_0v (fun _ => activeSpan129) n6099_0_0t6
private theorem n6099_0_0j7 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t7
private theorem n6099_0_0j8 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t8
private theorem n6099_0_0j9 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6099_0_0v (by simp) n6099_0_0t9
private theorem n6099_0_0j4 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6099_valid endpointValue6100_valid endpointPass6099_4
private theorem n6099_0_0j10 : SpanFeatureComponent (atomOwner ⟨6099,by decide⟩) 129 (⟨91979669,141557760,by decide,by decide⟩ : ℚ) (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6099_valid endpointValue6100_valid endpointPass6099_10
theorem atomReplay6099 : Numerics.SpanFeatureBounds (atomOwner ⟨6099,by decide⟩) (atomSpan ⟨6099,by decide⟩) (atomLeft ⟨6099,by decide⟩) (atomRight ⟨6099,by decide⟩) := by
  have hs : atomSpan ⟨6099,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6099,by decide⟩ = (⟨91979669,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6099,by decide⟩ = (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6099_0_0j0
  · exact n6099_0_0j1
  · exact n6099_0_0j2
  · exact n6099_0_0j3
  · exact n6099_0_0j4
  · exact n6099_0_0j5
  · exact n6099_0_0j6
  · exact n6099_0_0j7
  · exact n6099_0_0j8
  · exact n6099_0_0j9
  · exact n6099_0_0j10
private theorem n6100_0_0j0 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t0
private theorem n6100_0_0j1 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t1
private theorem n6100_0_0j2 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t2
private theorem n6100_0_0j3 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t3
private theorem n6100_0_0j5 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t5
private theorem n6100_0_0j6 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6100_0_0v (fun _ => activeSpan129) n6100_0_0t6
private theorem n6100_0_0j7 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t7
private theorem n6100_0_0j8 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t8
private theorem n6100_0_0j9 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6100_0_0v (by simp) n6100_0_0t9
private theorem n6100_0_0j4 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6100_valid endpointValue6101_valid endpointPass6100_4
private theorem n6100_0_0j10 : SpanFeatureComponent (atomOwner ⟨6100,by decide⟩) 129 (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) (⟨33269,51200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6100_valid endpointValue6101_valid endpointPass6100_10
theorem atomReplay6100 : Numerics.SpanFeatureBounds (atomOwner ⟨6100,by decide⟩) (atomSpan ⟨6100,by decide⟩) (atomLeft ⟨6100,by decide⟩) (atomRight ⟨6100,by decide⟩) := by
  have hs : atomSpan ⟨6100,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6100,by decide⟩ = (⟨3679236433,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6100,by decide⟩ = (⟨33269,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6100_0_0j0
  · exact n6100_0_0j1
  · exact n6100_0_0j2
  · exact n6100_0_0j3
  · exact n6100_0_0j4
  · exact n6100_0_0j5
  · exact n6100_0_0j6
  · exact n6100_0_0j7
  · exact n6100_0_0j8
  · exact n6100_0_0j9
  · exact n6100_0_0j10
private theorem n6101_0_0j0 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t0
private theorem n6101_0_0j1 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t1
private theorem n6101_0_0j2 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t2
private theorem n6101_0_0j3 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t3
private theorem n6101_0_0j5 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t5
private theorem n6101_0_0j6 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6101_0_0v (fun _ => activeSpan129) n6101_0_0t6
private theorem n6101_0_0j7 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t7
private theorem n6101_0_0j8 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t8
private theorem n6101_0_0j9 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6101_0_0v (by simp) n6101_0_0t9
private theorem n6101_0_0j4 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6101_valid endpointValue6102_valid endpointPass6101_4
private theorem n6101_0_0j10 : SpanFeatureComponent (atomOwner ⟨6101,by decide⟩) 129 (⟨33269,51200,by decide,by decide⟩ : ℚ) (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6101_valid endpointValue6102_valid endpointPass6101_10
theorem atomReplay6101 : Numerics.SpanFeatureBounds (atomOwner ⟨6101,by decide⟩) (atomSpan ⟨6101,by decide⟩) (atomLeft ⟨6101,by decide⟩) (atomRight ⟨6101,by decide⟩) := by
  have hs : atomSpan ⟨6101,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6101,by decide⟩ = (⟨33269,51200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6101,by decide⟩ = (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6101_0_0j0
  · exact n6101_0_0j1
  · exact n6101_0_0j2
  · exact n6101_0_0j3
  · exact n6101_0_0j4
  · exact n6101_0_0j5
  · exact n6101_0_0j6
  · exact n6101_0_0j7
  · exact n6101_0_0j8
  · exact n6101_0_0j9
  · exact n6101_0_0j10
private theorem n6102_0_0j0 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t0
private theorem n6102_0_0j1 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t1
private theorem n6102_0_0j2 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t2
private theorem n6102_0_0j3 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t3
private theorem n6102_0_0j5 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t5
private theorem n6102_0_0j6 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6102_0_0v (fun _ => activeSpan129) n6102_0_0t6
private theorem n6102_0_0j7 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t7
private theorem n6102_0_0j8 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t8
private theorem n6102_0_0j9 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6102_0_0v (by simp) n6102_0_0t9
private theorem n6102_0_0j4 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6102_valid endpointValue6103_valid endpointPass6102_4
private theorem n6102_0_0j10 : SpanFeatureComponent (atomOwner ⟨6102,by decide⟩) 129 (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) (⟨91984507,141557760,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6102_valid endpointValue6103_valid endpointPass6102_10
theorem atomReplay6102 : Numerics.SpanFeatureBounds (atomOwner ⟨6102,by decide⟩) (atomSpan ⟨6102,by decide⟩) (atomLeft ⟨6102,by decide⟩) (atomRight ⟨6102,by decide⟩) := by
  have hs : atomSpan ⟨6102,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6102,by decide⟩ = (⟨3679333199,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6102,by decide⟩ = (⟨91984507,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6102_0_0j0
  · exact n6102_0_0j1
  · exact n6102_0_0j2
  · exact n6102_0_0j3
  · exact n6102_0_0j4
  · exact n6102_0_0j5
  · exact n6102_0_0j6
  · exact n6102_0_0j7
  · exact n6102_0_0j8
  · exact n6102_0_0j9
  · exact n6102_0_0j10
private theorem n6103_0_0j0 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t0
private theorem n6103_0_0j1 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t1
private theorem n6103_0_0j2 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t2
private theorem n6103_0_0j3 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t3
private theorem n6103_0_0j5 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t5
private theorem n6103_0_0j6 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6103_0_0v (fun _ => activeSpan129) n6103_0_0t6
private theorem n6103_0_0j7 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t7
private theorem n6103_0_0j8 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t8
private theorem n6103_0_0j9 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6103_0_0v (by simp) n6103_0_0t9
private theorem n6103_0_0j4 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6103_valid endpointValue6104_valid endpointPass6103_4
private theorem n6103_0_0j10 : SpanFeatureComponent (atomOwner ⟨6103,by decide⟩) 129 (⟨91984507,141557760,by decide,by decide⟩ : ℚ) (⟨27255011,41943040,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6103_valid endpointValue6104_valid endpointPass6103_10
theorem atomReplay6103 : Numerics.SpanFeatureBounds (atomOwner ⟨6103,by decide⟩) (atomSpan ⟨6103,by decide⟩) (atomLeft ⟨6103,by decide⟩) (atomRight ⟨6103,by decide⟩) := by
  have hs : atomSpan ⟨6103,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6103,by decide⟩ = (⟨91984507,141557760,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6103,by decide⟩ = (⟨27255011,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6103_0_0j0
  · exact n6103_0_0j1
  · exact n6103_0_0j2
  · exact n6103_0_0j3
  · exact n6103_0_0j4
  · exact n6103_0_0j5
  · exact n6103_0_0j6
  · exact n6103_0_0j7
  · exact n6103_0_0j8
  · exact n6103_0_0j9
  · exact n6103_0_0j10
private theorem n6104_0_0j0 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t0
private theorem n6104_0_0j1 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t1
private theorem n6104_0_0j2 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t2
private theorem n6104_0_0j3 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t3
private theorem n6104_0_0j5 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t5
private theorem n6104_0_0j6 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6104_0_0v (fun _ => activeSpan129) n6104_0_0t6
private theorem n6104_0_0j7 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t7
private theorem n6104_0_0j8 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t8
private theorem n6104_0_0j9 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6104_0_0v (by simp) n6104_0_0t9
private theorem n6104_0_0j4 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6104_valid endpointValue6105_valid endpointPass6104_4
private theorem n6104_0_0j10 : SpanFeatureComponent (atomOwner ⟨6104,by decide⟩) 129 (⟨27255011,41943040,by decide,by decide⟩ : ℚ) (⟨57491747,88473600,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6104_valid endpointValue6105_valid endpointPass6104_10
theorem atomReplay6104 : Numerics.SpanFeatureBounds (atomOwner ⟨6104,by decide⟩) (atomSpan ⟨6104,by decide⟩) (atomLeft ⟨6104,by decide⟩) (atomRight ⟨6104,by decide⟩) := by
  have hs : atomSpan ⟨6104,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6104,by decide⟩ = (⟨27255011,41943040,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6104,by decide⟩ = (⟨57491747,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6104_0_0j0
  · exact n6104_0_0j1
  · exact n6104_0_0j2
  · exact n6104_0_0j3
  · exact n6104_0_0j4
  · exact n6104_0_0j5
  · exact n6104_0_0j6
  · exact n6104_0_0j7
  · exact n6104_0_0j8
  · exact n6104_0_0j9
  · exact n6104_0_0j10
private theorem n6105_0_0j0 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t0
private theorem n6105_0_0j1 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t1
private theorem n6105_0_0j2 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t2
private theorem n6105_0_0j3 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t3
private theorem n6105_0_0j5 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t5
private theorem n6105_0_0j6 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6105_0_0v (fun _ => activeSpan129) n6105_0_0t6
private theorem n6105_0_0j7 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t7
private theorem n6105_0_0j8 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t8
private theorem n6105_0_0j9 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6105_0_0v (by simp) n6105_0_0t9
private theorem n6105_0_0j4 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6105_valid endpointValue6106_valid endpointPass6105_4
private theorem n6105_0_0j10 : SpanFeatureComponent (atomOwner ⟨6105,by decide⟩) 129 (⟨57491747,88473600,by decide,by decide⟩ : ℚ) (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6105_valid endpointValue6106_valid endpointPass6105_10
theorem atomReplay6105 : Numerics.SpanFeatureBounds (atomOwner ⟨6105,by decide⟩) (atomSpan ⟨6105,by decide⟩) (atomLeft ⟨6105,by decide⟩) (atomRight ⟨6105,by decide⟩) := by
  have hs : atomSpan ⟨6105,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6105,by decide⟩ = (⟨57491747,88473600,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6105,by decide⟩ = (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6105_0_0j0
  · exact n6105_0_0j1
  · exact n6105_0_0j2
  · exact n6105_0_0j3
  · exact n6105_0_0j4
  · exact n6105_0_0j5
  · exact n6105_0_0j6
  · exact n6105_0_0j7
  · exact n6105_0_0j8
  · exact n6105_0_0j9
  · exact n6105_0_0j10
private theorem n6106_0_0j0 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t0
private theorem n6106_0_0j1 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t1
private theorem n6106_0_0j2 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t2
private theorem n6106_0_0j3 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t3
private theorem n6106_0_0j5 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t5
private theorem n6106_0_0j6 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6106_0_0v (fun _ => activeSpan129) n6106_0_0t6
private theorem n6106_0_0j7 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t7
private theorem n6106_0_0j8 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t8
private theorem n6106_0_0j9 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6106_0_0v (by simp) n6106_0_0t9
private theorem n6106_0_0j4 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6106_valid endpointValue6107_valid endpointPass6106_4
private theorem n6106_0_0j10 : SpanFeatureComponent (atomOwner ⟨6106,by decide⟩) 129 (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) (⟨17034999,26214400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6106_valid endpointValue6107_valid endpointPass6106_10
theorem atomReplay6106 : Numerics.SpanFeatureBounds (atomOwner ⟨6106,by decide⟩) (atomSpan ⟨6106,by decide⟩) (atomLeft ⟨6106,by decide⟩) (atomRight ⟨6106,by decide⟩) := by
  have hs : atomSpan ⟨6106,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6106,by decide⟩ = (⟨3679516243,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6106,by decide⟩ = (⟨17034999,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6106_0_0j0
  · exact n6106_0_0j1
  · exact n6106_0_0j2
  · exact n6106_0_0j3
  · exact n6106_0_0j4
  · exact n6106_0_0j5
  · exact n6106_0_0j6
  · exact n6106_0_0j7
  · exact n6106_0_0j8
  · exact n6106_0_0j9
  · exact n6106_0_0j10
private theorem n6107_0_0j0 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t0
private theorem n6107_0_0j1 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t1
private theorem n6107_0_0j2 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t2
private theorem n6107_0_0j3 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t3
private theorem n6107_0_0j5 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t5
private theorem n6107_0_0j6 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6107_0_0v (fun _ => activeSpan129) n6107_0_0t6
private theorem n6107_0_0j7 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t7
private theorem n6107_0_0j8 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t8
private theorem n6107_0_0j9 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6107_0_0v (by simp) n6107_0_0t9
private theorem n6107_0_0j4 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6107_valid endpointValue6108_valid endpointPass6107_4
private theorem n6107_0_0j10 : SpanFeatureComponent (atomOwner ⟨6107,by decide⟩) 129 (⟨17034999,26214400,by decide,by decide⟩ : ℚ) (⟨147184097,226492416,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6107_valid endpointValue6108_valid endpointPass6107_10
theorem atomReplay6107 : Numerics.SpanFeatureBounds (atomOwner ⟨6107,by decide⟩) (atomSpan ⟨6107,by decide⟩) (atomLeft ⟨6107,by decide⟩) (atomRight ⟨6107,by decide⟩) := by
  have hs : atomSpan ⟨6107,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6107,by decide⟩ = (⟨17034999,26214400,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6107,by decide⟩ = (⟨147184097,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6107_0_0j0
  · exact n6107_0_0j1
  · exact n6107_0_0j2
  · exact n6107_0_0j3
  · exact n6107_0_0j4
  · exact n6107_0_0j5
  · exact n6107_0_0j6
  · exact n6107_0_0j7
  · exact n6107_0_0j8
  · exact n6107_0_0j9
  · exact n6107_0_0j10
private theorem n6108_0_0j0 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t0
private theorem n6108_0_0j1 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t1
private theorem n6108_0_0j2 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t2
private theorem n6108_0_0j3 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t3
private theorem n6108_0_0j5 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t5
private theorem n6108_0_0j6 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6108_0_0v (fun _ => activeSpan129) n6108_0_0t6
private theorem n6108_0_0j7 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t7
private theorem n6108_0_0j8 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t8
private theorem n6108_0_0j9 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6108_0_0v (by simp) n6108_0_0t9
private theorem n6108_0_0j4 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6108_valid endpointValue6109_valid endpointPass6108_4
private theorem n6108_0_0j10 : SpanFeatureComponent (atomOwner ⟨6108,by decide⟩) 129 (⟨147184097,226492416,by decide,by decide⟩ : ℚ) (⟨1437361,2211840,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6108_valid endpointValue6109_valid endpointPass6108_10
theorem atomReplay6108 : Numerics.SpanFeatureBounds (atomOwner ⟨6108,by decide⟩) (atomSpan ⟨6108,by decide⟩) (atomLeft ⟨6108,by decide⟩) (atomRight ⟨6108,by decide⟩) := by
  have hs : atomSpan ⟨6108,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6108,by decide⟩ = (⟨147184097,226492416,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6108,by decide⟩ = (⟨1437361,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6108_0_0j0
  · exact n6108_0_0j1
  · exact n6108_0_0j2
  · exact n6108_0_0j3
  · exact n6108_0_0j4
  · exact n6108_0_0j5
  · exact n6108_0_0j6
  · exact n6108_0_0j7
  · exact n6108_0_0j8
  · exact n6108_0_0j9
  · exact n6108_0_0j10
private theorem n6109_0_0j0 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t0
private theorem n6109_0_0j1 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t1
private theorem n6109_0_0j2 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t2
private theorem n6109_0_0j3 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t3
private theorem n6109_0_0j5 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t5
private theorem n6109_0_0j6 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6109_0_0v (fun _ => activeSpan129) n6109_0_0t6
private theorem n6109_0_0j7 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t7
private theorem n6109_0_0j8 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t8
private theorem n6109_0_0j9 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6109_0_0v (by simp) n6109_0_0t9
private theorem n6109_0_0j4 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6109_valid endpointValue6110_valid endpointPass6109_4
private theorem n6109_0_0j10 : SpanFeatureComponent (atomOwner ⟨6109,by decide⟩) 129 (⟨1437361,2211840,by decide,by decide⟩ : ℚ) (⟨136284629,209715200,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6109_valid endpointValue6110_valid endpointPass6109_10
theorem atomReplay6109 : Numerics.SpanFeatureBounds (atomOwner ⟨6109,by decide⟩) (atomSpan ⟨6109,by decide⟩) (atomLeft ⟨6109,by decide⟩) (atomRight ⟨6109,by decide⟩) := by
  have hs : atomSpan ⟨6109,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6109,by decide⟩ = (⟨1437361,2211840,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6109,by decide⟩ = (⟨136284629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6109_0_0j0
  · exact n6109_0_0j1
  · exact n6109_0_0j2
  · exact n6109_0_0j3
  · exact n6109_0_0j4
  · exact n6109_0_0j5
  · exact n6109_0_0j6
  · exact n6109_0_0j7
  · exact n6109_0_0j8
  · exact n6109_0_0j9
  · exact n6109_0_0j10
private theorem n6110_0_0j0 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t0
private theorem n6110_0_0j1 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t1
private theorem n6110_0_0j2 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t2
private theorem n6110_0_0j3 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t3
private theorem n6110_0_0j5 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t5
private theorem n6110_0_0j6 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6110_0_0v (fun _ => activeSpan129) n6110_0_0t6
private theorem n6110_0_0j7 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t7
private theorem n6110_0_0j8 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t8
private theorem n6110_0_0j9 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6110_0_0v (by simp) n6110_0_0t9
private theorem n6110_0_0j4 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6110_valid endpointValue6111_valid endpointPass6110_4
private theorem n6110_0_0j10 : SpanFeatureComponent (atomOwner ⟨6110,by decide⟩) 129 (⟨136284629,209715200,by decide,by decide⟩ : ℚ) (⟨459965611,707788800,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6110_valid endpointValue6111_valid endpointPass6110_10
theorem atomReplay6110 : Numerics.SpanFeatureBounds (atomOwner ⟨6110,by decide⟩) (atomSpan ⟨6110,by decide⟩) (atomLeft ⟨6110,by decide⟩) (atomRight ⟨6110,by decide⟩) := by
  have hs : atomSpan ⟨6110,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6110,by decide⟩ = (⟨136284629,209715200,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6110,by decide⟩ = (⟨459965611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6110_0_0j0
  · exact n6110_0_0j1
  · exact n6110_0_0j2
  · exact n6110_0_0j3
  · exact n6110_0_0j4
  · exact n6110_0_0j5
  · exact n6110_0_0j6
  · exact n6110_0_0j7
  · exact n6110_0_0j8
  · exact n6110_0_0j9
  · exact n6110_0_0j10
private theorem n6111_0_0j0 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨0,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t0
private theorem n6111_0_0j1 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨1,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t1
private theorem n6111_0_0j2 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨2,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t2
private theorem n6111_0_0j3 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨3,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t3
private theorem n6111_0_0j5 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨5,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t5
private theorem n6111_0_0j6 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨6,by decide⟩ :=
  checked_atom_component (useActive := true) (active := activeNodes129) n6111_0_0v (fun _ => activeSpan129) n6111_0_0t6
private theorem n6111_0_0j7 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨7,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t7
private theorem n6111_0_0j8 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨8,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t8
private theorem n6111_0_0j9 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨9,by decide⟩ :=
  checked_atom_component (useActive := false) (active := []) n6111_0_0v (by simp) n6111_0_0t9
private theorem n6111_0_0j4 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨4,by decide⟩ := by
  apply checked_residual_region_component (by decide +kernel) (by decide +kernel) (derivativeRegion136.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_residual_check endpointValue6111_valid endpointValue6112_valid endpointPass6111_4
private theorem n6111_0_0j10 : SpanFeatureComponent (atomOwner ⟨6111,by decide⟩) 129 (⟨459965611,707788800,by decide,by decide⟩ : ℚ) (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) ⟨10,by decide⟩ := by
  apply checked_arc_amplitude_region_component (by decide +kernel) (by decide +kernel) (by unfold arcSpan; decide) (derivativeRegion384.mono_rat (by decide +kernel) (by decide +kernel))
  exact endpoint_arc_check endpointValue6111_valid endpointValue6112_valid endpointPass6111_10
theorem atomReplay6111 : Numerics.SpanFeatureBounds (atomOwner ⟨6111,by decide⟩) (atomSpan ⟨6111,by decide⟩) (atomLeft ⟨6111,by decide⟩) (atomRight ⟨6111,by decide⟩) := by
  have hs : atomSpan ⟨6111,by decide⟩ = 129 := by decide +kernel
  have hl : atomLeft ⟨6111,by decide⟩ = (⟨459965611,707788800,by decide,by decide⟩ : ℚ) := by decide +kernel
  have hr : atomRight ⟨6111,by decide⟩ = (⟨3679763869,5662310400,by decide,by decide⟩ : ℚ) := by decide +kernel
  rw [hs,hl,hr]
  apply spanFeature_of_components
  intro j
  fin_cases j
  · exact n6111_0_0j0
  · exact n6111_0_0j1
  · exact n6111_0_0j2
  · exact n6111_0_0j3
  · exact n6111_0_0j4
  · exact n6111_0_0j5
  · exact n6111_0_0j6
  · exact n6111_0_0j7
  · exact n6111_0_0j8
  · exact n6111_0_0j9
  · exact n6111_0_0j10

theorem replayPart190 : CoversIndices AtomReplayed 6080 6112 := by
  refine coversIndices_of_fin (P := AtomReplayed) 6080 32 ?_
  intro i
  fin_cases i
  · intro h
    exact atomReplay6080
  · intro h
    exact atomReplay6081
  · intro h
    exact atomReplay6082
  · intro h
    exact atomReplay6083
  · intro h
    exact atomReplay6084
  · intro h
    exact atomReplay6085
  · intro h
    exact atomReplay6086
  · intro h
    exact atomReplay6087
  · intro h
    exact atomReplay6088
  · intro h
    exact atomReplay6089
  · intro h
    exact atomReplay6090
  · intro h
    exact atomReplay6091
  · intro h
    exact atomReplay6092
  · intro h
    exact atomReplay6093
  · intro h
    exact atomReplay6094
  · intro h
    exact atomReplay6095
  · intro h
    exact atomReplay6096
  · intro h
    exact atomReplay6097
  · intro h
    exact atomReplay6098
  · intro h
    exact atomReplay6099
  · intro h
    exact atomReplay6100
  · intro h
    exact atomReplay6101
  · intro h
    exact atomReplay6102
  · intro h
    exact atomReplay6103
  · intro h
    exact atomReplay6104
  · intro h
    exact atomReplay6105
  · intro h
    exact atomReplay6106
  · intro h
    exact atomReplay6107
  · intro h
    exact atomReplay6108
  · intro h
    exact atomReplay6109
  · intro h
    exact atomReplay6110
  · intro h
    exact atomReplay6111
end Frankl.CertificateFeature
